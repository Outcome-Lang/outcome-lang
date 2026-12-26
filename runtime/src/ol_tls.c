/* Non-blocking TLS 1.2/1.3 server support via dynamically loaded OpenSSL
   (libssl + libcrypto) using memory BIOs.

   Using memory BIOs keeps all socket I/O in OCaml's cross-platform event loop
   (epoll / kqueue / WSAPoll / poll) across IPv4, IPv6, HTTP/1.1, and WebSockets,
   with zero extra opam dependencies and no link-time libssl-dev requirement. */

#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
typedef HMODULE lib_handle;
#else
#include <dlfcn.h>
typedef void *lib_handle;
#endif

#include <caml/alloc.h>
#include <caml/custom.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>

/* Stable OpenSSL 1.1 / 3.x ABI constants */
#define OL_SSL_FILETYPE_PEM              1
#define OL_SSL_CTRL_SET_MIN_PROTO_VER    123
#define OL_TLS1_2_VERSION                0x0303
#define OL_SSL_ERROR_NONE                0
#define OL_SSL_ERROR_WANT_READ           2
#define OL_SSL_ERROR_WANT_WRITE          3
#define OL_SSL_ERROR_ZERO_RETURN         6
#define OL_BIO_CTRL_PENDING              10

typedef void OSSL_METHOD;
typedef void OSSL_CTX;
typedef void OSSL_SSL;
typedef void OSSL_BIO_METHOD;
typedef void OSSL_BIO;

typedef struct {
  int loaded;
  int failed;
  const OSSL_METHOD *(*TLS_server_method)(void);
  OSSL_CTX *(*SSL_CTX_new)(const OSSL_METHOD *);
  void (*SSL_CTX_free)(OSSL_CTX *);
  long (*SSL_CTX_ctrl)(OSSL_CTX *, int, long, void *);
  int (*SSL_CTX_use_certificate_chain_file)(OSSL_CTX *, const char *);
  int (*SSL_CTX_use_PrivateKey_file)(OSSL_CTX *, const char *, int);
  int (*SSL_CTX_check_private_key)(const OSSL_CTX *);
  OSSL_SSL *(*SSL_new)(OSSL_CTX *);
  void (*SSL_free)(OSSL_SSL *);
  void (*SSL_set_accept_state)(OSSL_SSL *);
  void (*SSL_set_bio)(OSSL_SSL *, OSSL_BIO *, OSSL_BIO *);
  int (*SSL_do_handshake)(OSSL_SSL *);
  int (*SSL_is_init_finished)(const OSSL_SSL *);
  int (*SSL_read)(OSSL_SSL *, void *, int);
  int (*SSL_write)(OSSL_SSL *, const void *, int);
  int (*SSL_shutdown)(OSSL_SSL *);
  int (*SSL_get_error)(const OSSL_SSL *, int);
  const OSSL_BIO_METHOD *(*BIO_s_mem)(void);
  OSSL_BIO *(*BIO_new)(const OSSL_BIO_METHOD *);
  int (*BIO_read)(OSSL_BIO *, void *, int);
  int (*BIO_write)(OSSL_BIO *, const void *, int);
  long (*BIO_ctrl)(OSSL_BIO *, int, long, void *);
  unsigned long (*ERR_get_error)(void);
  void (*ERR_error_string_n)(unsigned long, char *, size_t);
} ossl_api;

static ossl_api api = { 0 };

static lib_handle open_lib(const char *path)
{
#ifdef _WIN32
  if (strchr(path, '\\') != NULL || strchr(path, '/') != NULL) {
    return LoadLibraryExA(path, NULL, LOAD_WITH_ALTERED_SEARCH_PATH);
  }
  /* A bare name: beside ol.exe, in System32, or on the PATH. LoadLibrary
     would look in the current directory too, before the PATH, and ol may be
     run in a directory whose files are someone else's. */
  HMODULE h = LoadLibraryExA(path, NULL, LOAD_LIBRARY_SEARCH_APPLICATION_DIR | LOAD_LIBRARY_SEARCH_SYSTEM32);
  if (h) return h;
  const char *dirs = getenv("PATH");
  char full[MAX_PATH];
  DWORD n = dirs ? SearchPathA(dirs, path, NULL, sizeof(full), full, NULL) : 0;
  return n > 0 && n < sizeof(full) ? LoadLibraryExA(full, NULL, LOAD_WITH_ALTERED_SEARCH_PATH) : NULL;
#else
  return dlopen(path, RTLD_LAZY | RTLD_LOCAL);
#endif
}

static void *find_sym(lib_handle a, lib_handle b, const char *name)
{
#ifdef _WIN32
  void *p = a ? (void *)GetProcAddress(a, name) : NULL;
  if (!p && b) p = (void *)GetProcAddress(b, name);
  return p;
#else
  void *p = a ? dlsym(a, name) : NULL;
  if (!p && b) p = dlsym(b, name);
  return p;
#endif
}

#ifdef _WIN32
/* The libcrypto in the folder libssl was loaded from. Windows does not search
   what libssl depends on for a name, so libcrypto is asked for by itself, and
   the first one on the PATH can be another program's, of another version:
   with a structure made by one and read by the other, memory is corrupted. */
static lib_handle crypto_beside(lib_handle ssl)
{
  char path[MAX_PATH + 8], rest[64];
  DWORD n = GetModuleFileNameA(ssl, path, MAX_PATH);
  if (n == 0 || n >= MAX_PATH) return NULL;
  char *name = strrchr(path, '\\');
  if (name == NULL || _strnicmp(++name, "libssl", 6) != 0 || strlen(name + 6) >= sizeof(rest)) return NULL;
  strcpy(rest, name + 6);
  strcpy(name, "libcrypto");
  strcat(name, rest);
  return LoadLibraryExA(path, NULL, LOAD_WITH_ALTERED_SEARCH_PATH);
}
#endif

static int ensure_openssl(void)
{
  if (api.loaded) return 1;
  if (api.failed) return 0;

  lib_handle ssl_lib = NULL;
  lib_handle crypto_lib = NULL;

  const char *env_ssl = getenv("OL_LIBSSL");
  if (env_ssl && env_ssl[0] != '\0') {
    ssl_lib = open_lib(env_ssl);
  }
#ifdef _WIN32
  const char *ssl_candidates[] = {
    "libssl-3-x64.dll",
    "libssl-3.dll",
    "C:\\Program Files\\Git\\mingw64\\bin\\libssl-3-x64.dll",
    NULL
  };
  const char *crypto_candidates[] = { NULL }; /* crypto_beside */
#elif defined(__APPLE__)
  const char *ssl_candidates[] = {
    "libssl.3.dylib",
    "/opt/homebrew/opt/openssl@3/lib/libssl.3.dylib",
    "/usr/local/opt/openssl@3/lib/libssl.3.dylib",
    NULL
  };
  const char *crypto_candidates[] = {
    "libcrypto.3.dylib",
    "/opt/homebrew/opt/openssl@3/lib/libcrypto.3.dylib",
    "/usr/local/opt/openssl@3/lib/libcrypto.3.dylib",
    NULL
  };
#else
  const char *ssl_candidates[] = {
    "libssl.so.3",
    NULL
  };
  const char *crypto_candidates[] = {
    "libcrypto.so.3",
    NULL
  };
#endif

  const char *env_crypto = getenv("OL_LIBCRYPTO");
  if (env_crypto && env_crypto[0] != '\0') {
    crypto_lib = open_lib(env_crypto);
  }
#ifdef _WIN32
  if (ssl_lib && !crypto_lib) crypto_lib = crypto_beside(ssl_lib);
#endif
  for (int i = 0; !ssl_lib && ssl_candidates[i] != NULL; i++) {
    ssl_lib = open_lib(ssl_candidates[i]);
#ifdef _WIN32
    if (ssl_lib && !crypto_lib && !(crypto_lib = crypto_beside(ssl_lib))) {
      FreeLibrary(ssl_lib);
      ssl_lib = NULL;
    }
#endif
  }
  for (int i = 0; !crypto_lib && crypto_candidates[i] != NULL; i++) {
    crypto_lib = open_lib(crypto_candidates[i]);
  }
  if (!ssl_lib) {
    api.failed = 1;
    return 0;
  }

#define LOAD(fn) do { \
    *(void **)(&api.fn) = find_sym(ssl_lib, crypto_lib, #fn); \
    if (!api.fn) { api.failed = 1; return 0; } \
  } while (0)

  LOAD(TLS_server_method);
  LOAD(SSL_CTX_new);
  LOAD(SSL_CTX_free);
  LOAD(SSL_CTX_ctrl);
  LOAD(SSL_CTX_use_certificate_chain_file);
  LOAD(SSL_CTX_use_PrivateKey_file);
  LOAD(SSL_CTX_check_private_key);
  LOAD(SSL_new);
  LOAD(SSL_free);
  LOAD(SSL_set_accept_state);
  LOAD(SSL_set_bio);
  LOAD(SSL_do_handshake);
  LOAD(SSL_is_init_finished);
  LOAD(SSL_read);
  LOAD(SSL_write);
  LOAD(SSL_shutdown);
  LOAD(SSL_get_error);
  LOAD(BIO_s_mem);
  LOAD(BIO_new);
  LOAD(BIO_read);
  LOAD(BIO_write);
  LOAD(BIO_ctrl);
  LOAD(ERR_get_error);
  LOAD(ERR_error_string_n);
#undef LOAD

  api.loaded = 1;
  return 1;
}

static void last_ssl_error(char *buf, size_t len)
{
  unsigned long e = api.ERR_get_error();
  if (e == 0) {
    snprintf(buf, len, "TLS error");
  } else {
    api.ERR_error_string_n(e, buf, len);
  }
  while (api.ERR_get_error() != 0) {}
}

#define Ctx_val(v) (*((OSSL_CTX **)Data_custom_val(v)))

static void tls_ctx_finalize(value v)
{
  OSSL_CTX *ctx = Ctx_val(v);
  if (ctx != NULL && api.loaded) {
    api.SSL_CTX_free(ctx);
    Ctx_val(v) = NULL;
  }
}

static struct custom_operations tls_ctx_ops = {
  "ol_tls_ctx",
  tls_ctx_finalize,
  custom_compare_default,
  custom_hash_default,
  custom_serialize_default,
  custom_deserialize_default,
  custom_compare_ext_default,
  custom_fixed_length_default
};

typedef struct {
  OSSL_SSL *ssl;
  OSSL_BIO *rbio;
  OSSL_BIO *wbio;
} ol_tls_conn;

#define Conn_val(v) (*((ol_tls_conn **)Data_custom_val(v)))

static void tls_conn_finalize(value v)
{
  ol_tls_conn *c = Conn_val(v);
  if (c != NULL) {
    if (c->ssl != NULL && api.loaded) {
      api.SSL_free(c->ssl); /* frees owned rbio and wbio too */
    }
    free(c);
    Conn_val(v) = NULL;
  }
}

static struct custom_operations tls_conn_ops = {
  "ol_tls_conn",
  tls_conn_finalize,
  custom_compare_default,
  custom_hash_default,
  custom_serialize_default,
  custom_deserialize_default,
  custom_compare_ext_default,
  custom_fixed_length_default
};

value ol_tls_available(value unit)
{
  (void)unit;
  return Val_bool(ensure_openssl());
}

value ol_tls_ctx_create(value v_cert, value v_key)
{
  CAMLparam2(v_cert, v_key);
  CAMLlocal1(res);
  if (!ensure_openssl()) {
    caml_failwith("TLS requested (--tls-cert/--tls-key) but OpenSSL (libssl) could not be loaded; install OpenSSL 3 or set OL_LIBSSL");
  }
  const OSSL_METHOD *meth = api.TLS_server_method();
  if (!meth) caml_failwith("TLS: TLS_server_method failed");
  OSSL_CTX *ctx = api.SSL_CTX_new(meth);
  if (!ctx) caml_failwith("TLS: SSL_CTX_new failed");

  /* Enforce TLS 1.2 minimum (fail closed if OpenSSL rejects it). */
  if (api.SSL_CTX_ctrl(ctx, OL_SSL_CTRL_SET_MIN_PROTO_VER, OL_TLS1_2_VERSION, NULL) != 1) {
    char err[256];
    last_ssl_error(err, sizeof(err));
    api.SSL_CTX_free(ctx);
    caml_failwith(err);
  }

  char err[256];
  if (api.SSL_CTX_use_certificate_chain_file(ctx, String_val(v_cert)) != 1) {
    last_ssl_error(err, sizeof(err));
    api.SSL_CTX_free(ctx);
    caml_failwith(err);
  }
  if (api.SSL_CTX_use_PrivateKey_file(ctx, String_val(v_key), OL_SSL_FILETYPE_PEM) != 1) {
    last_ssl_error(err, sizeof(err));
    api.SSL_CTX_free(ctx);
    caml_failwith(err);
  }
  if (api.SSL_CTX_check_private_key(ctx) != 1) {
    last_ssl_error(err, sizeof(err));
    api.SSL_CTX_free(ctx);
    caml_failwith(err);
  }
  res = caml_alloc_custom(&tls_ctx_ops, sizeof(OSSL_CTX *), 0, 1);
  Ctx_val(res) = ctx;
  CAMLreturn(res);
}

value ol_tls_conn_create(value v_ctx)
{
  CAMLparam1(v_ctx);
  CAMLlocal1(res);
  OSSL_CTX *ctx = Ctx_val(v_ctx);
  OSSL_SSL *ssl = api.SSL_new(ctx);
  if (!ssl) caml_failwith("TLS: SSL_new failed");
  OSSL_BIO *rbio = api.BIO_new(api.BIO_s_mem());
  OSSL_BIO *wbio = api.BIO_new(api.BIO_s_mem());
  if (!rbio || !wbio) {
    api.SSL_free(ssl);
    caml_failwith("TLS: BIO_new failed");
  }
  api.SSL_set_bio(ssl, rbio, wbio);
  api.SSL_set_accept_state(ssl);
  ol_tls_conn *c = (ol_tls_conn *)malloc(sizeof(ol_tls_conn));
  if (!c) {
    api.SSL_free(ssl);
    caml_raise_out_of_memory();
  }
  c->ssl = ssl;
  c->rbio = rbio;
  c->wbio = wbio;
  res = caml_alloc_custom(&tls_conn_ops, sizeof(ol_tls_conn *), 0, 1);
  Conn_val(res) = c;
  CAMLreturn(res);
}

value ol_tls_feed(value v_conn, value v_buf, value v_off, value v_len)
{
  ol_tls_conn *c = Conn_val(v_conn);
  if (c == NULL || c->rbio == NULL) caml_failwith("TLS: connection closed");
  intnat off = Long_val(v_off);
  intnat len = Long_val(v_len);
  mlsize_t buf_len = caml_string_length(v_buf);
  if (off < 0 || len < 0 || (uintnat)off > buf_len || (uintnat)len > buf_len - (uintnat)off) {
    caml_invalid_argument("Ol_tls.feed: index out of bounds");
  }
  const unsigned char *p = (const unsigned char *)Bytes_val(v_buf) + off;
  intnat rem = len;
  while (rem > 0) {
    int chunk = rem > INT_MAX ? INT_MAX : (int)rem;
    int wrote = api.BIO_write(c->rbio, p, chunk);
    if (wrote <= 0) {
      char msg[256];
      last_ssl_error(msg, sizeof(msg));
      caml_failwith(msg);
    }
    p += wrote;
    rem -= wrote;
  }
  return Val_unit;
}

value ol_tls_take_out(value v_conn)
{
  CAMLparam1(v_conn);
  CAMLlocal1(res);
  ol_tls_conn *c = Conn_val(v_conn);
  if (c == NULL || c->wbio == NULL) CAMLreturn(caml_alloc_string(0));
  long pending = api.BIO_ctrl(c->wbio, OL_BIO_CTRL_PENDING, 0, NULL);
  if (pending <= 0) CAMLreturn(caml_alloc_string(0));
  if (pending > (1 << 22)) pending = (1 << 22);
  res = caml_alloc_string((mlsize_t)pending);
  int got = api.BIO_read(c->wbio, Bytes_val(res), (int)pending);
  if (got <= 0) CAMLreturn(caml_alloc_string(0));
  if (got < pending) {
    CAMLlocal1(trimmed);
    trimmed = caml_alloc_string((mlsize_t)got);
    memcpy(Bytes_val(trimmed), Bytes_val(res), (size_t)got);
    CAMLreturn(trimmed);
  }
  CAMLreturn(res);
}

/* Returns: 0 = Done, 1 = Want_io, -1 = Error (raises Failure) */
value ol_tls_handshake(value v_conn)
{
  ol_tls_conn *c = Conn_val(v_conn);
  if (c == NULL || c->ssl == NULL) caml_failwith("TLS: connection closed");
  if (api.SSL_is_init_finished(c->ssl)) return Val_int(0);
  int r = api.SSL_do_handshake(c->ssl);
  if (r == 1) return Val_int(0);
  int err = api.SSL_get_error(c->ssl, r);
  if (err == OL_SSL_ERROR_WANT_READ || err == OL_SSL_ERROR_WANT_WRITE) return Val_int(1);
  char msg[256];
  last_ssl_error(msg, sizeof(msg));
  caml_failwith(msg);
  return Val_int(-1);
}

/* Returns: (status, string): 0 = Data, 1 = Want_io, 2 = Eof; raises Failure on protocol error */
value ol_tls_read(value v_conn, value v_max)
{
  CAMLparam2(v_conn, v_max);
  CAMLlocal2(pair, str);
  ol_tls_conn *c = Conn_val(v_conn);
  if (c == NULL || c->ssl == NULL) caml_failwith("TLS: connection closed");
  int max_n = Int_val(v_max);
  if (max_n < 1) max_n = 1;
  if (max_n > 65536) max_n = 65536;
  char stack_buf[16384];
  char *buf = max_n <= 16384 ? stack_buf : (char *)malloc((size_t)max_n);
  if (!buf) caml_raise_out_of_memory();
  int r = api.SSL_read(c->ssl, buf, max_n);
  if (r > 0) {
    str = caml_alloc_string((mlsize_t)r);
    memcpy(Bytes_val(str), buf, (size_t)r);
    if (buf != stack_buf) free(buf);
    pair = caml_alloc_tuple(2);
    Store_field(pair, 0, Val_int(0));
    Store_field(pair, 1, str);
    CAMLreturn(pair);
  }
  if (buf != stack_buf) free(buf);
  int err = api.SSL_get_error(c->ssl, r);
  if (err == OL_SSL_ERROR_WANT_READ || err == OL_SSL_ERROR_WANT_WRITE) {
    str = caml_alloc_string(0);
    pair = caml_alloc_tuple(2);
    Store_field(pair, 0, Val_int(1));
    Store_field(pair, 1, str);
    CAMLreturn(pair);
  }
  if (err == OL_SSL_ERROR_ZERO_RETURN) {
    str = caml_alloc_string(0);
    pair = caml_alloc_tuple(2);
    Store_field(pair, 0, Val_int(2));
    Store_field(pair, 1, str);
    CAMLreturn(pair);
  }
  char msg[256];
  last_ssl_error(msg, sizeof(msg));
  caml_failwith(msg);
  CAMLreturn(Val_unit);
}

/* Returns bytes consumed (> 0), 0 if len == 0, or -1 on Want_io; raises Failure on error */
value ol_tls_write(value v_conn, value v_str, value v_off, value v_len)
{
  ol_tls_conn *c = Conn_val(v_conn);
  if (c == NULL || c->ssl == NULL) caml_failwith("TLS: connection closed");
  intnat off = Long_val(v_off);
  intnat len = Long_val(v_len);
  mlsize_t str_len = caml_string_length(v_str);
  if (off < 0 || len < 0 || (uintnat)off > str_len || (uintnat)len > str_len - (uintnat)off) {
    caml_invalid_argument("Ol_tls.write: index out of bounds");
  }
  if (len == 0) return Val_int(0);
  int chunk = len > 65536 ? 65536 : (int)len;
  int r = api.SSL_write(c->ssl, (const unsigned char *)String_val(v_str) + off, chunk);
  if (r > 0) return Val_int(r);
  int err = api.SSL_get_error(c->ssl, r);
  if (err == OL_SSL_ERROR_WANT_READ || err == OL_SSL_ERROR_WANT_WRITE) return Val_int(-1);
  char msg[256];
  last_ssl_error(msg, sizeof(msg));
  caml_failwith(msg);
  return Val_int(-1);
}

value ol_tls_shutdown(value v_conn)
{
  ol_tls_conn *c = Conn_val(v_conn);
  if (c != NULL && c->ssl != NULL) (void)api.SSL_shutdown(c->ssl);
  return Val_unit;
}
