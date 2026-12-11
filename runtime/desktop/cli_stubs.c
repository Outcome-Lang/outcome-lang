/* The app's command line: `APP cli WORDS...` talks to the running app over
   a TCP connection to 127.0.0.1 (the port and a secret token are in the
   app's data directory, readable by its user only). A thread accepts
   connections and reads one request line from each; the line becomes an
   event (7) of its own, with the connection's number; the host answers with
   ol_cli_reply, which writes the answer and closes the connection. */

#define _GNU_SOURCE
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
typedef SOCKET sock_t;
#define BAD_SOCK INVALID_SOCKET
#define close_sock closesocket
#else
#include <arpa/inet.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <pthread.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>
typedef int sock_t;
#define BAD_SOCK (-1)
#define close_sock close
#endif
#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0 /* macOS: SO_NOSIGPIPE, set on each connection */
#endif
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <caml/alloc.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <caml/signals.h>

void ol_push_event(int kind, int h, const char *data, size_t len, int code);

enum { EV_CLI = 7, MAX_CONNS = 64, MAX_LINE = 1 << 20 };

static sock_t srv = BAD_SOCK;
static sock_t conns[MAX_CONNS];
static int conn_used[MAX_CONNS];
static int active_readers = 0;

#ifdef _WIN32
static CRITICAL_SECTION lk;
static void lock(void) { EnterCriticalSection(&lk); }
static void unlock(void) { LeaveCriticalSection(&lk); }
#else
static pthread_mutex_t lk = PTHREAD_MUTEX_INITIALIZER;
static void lock(void) { pthread_mutex_lock(&lk); }
static void unlock(void) { pthread_mutex_unlock(&lk); }
#endif

/* A socket of the command line goes to no child: a process started while a
   request waits for its answer (a terminal the request opens) would hold the
   connection open, and the client would wait for that process to end. */
static void no_inherit(sock_t s) {
#ifdef _WIN32
  SetHandleInformation((HANDLE)s, HANDLE_FLAG_INHERIT, 0);
#else
  fcntl(s, F_SETFD, fcntl(s, F_GETFD) | FD_CLOEXEC);
#endif
}

/* a connection: a client that sends no line holds the command line up for
   at most 10 s; one that has gone away does not end the host (SIGPIPE) */
static void conn_opts(sock_t c) {
  no_inherit(c);
#ifdef _WIN32
  DWORD rcv_ms = 10000;
  DWORD snd_ms = 5000;
  setsockopt(c, SOL_SOCKET, SO_RCVTIMEO, (const char *)&rcv_ms, sizeof rcv_ms);
  setsockopt(c, SOL_SOCKET, SO_SNDTIMEO, (const char *)&snd_ms, sizeof snd_ms);
#else
  struct timeval rtv = { 10, 0 };
  struct timeval stv = { 5, 0 };
  setsockopt(c, SOL_SOCKET, SO_RCVTIMEO, &rtv, sizeof rtv);
  setsockopt(c, SOL_SOCKET, SO_SNDTIMEO, &stv, sizeof stv);
#ifdef SO_NOSIGPIPE
  int one = 1;
  setsockopt(c, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
#endif
}

/* One connection: read its request line within a total 10s wall-clock deadline
   on its own worker thread so a trickling client cannot stall the acceptor. */
static void serve(sock_t c) {
  conn_opts(c);
  char *buf = malloc(MAX_LINE);
  if (!buf) { close_sock(c); return; }
  size_t len = 0;
  int got_line = 0;
  time_t deadline = time(NULL) + 10;
  while (len < MAX_LINE - 1) {
    time_t now = time(NULL);
    if (now >= deadline) break;
    fd_set rfds;
    FD_ZERO(&rfds);
    FD_SET(c, &rfds);
    struct timeval tv;
    tv.tv_sec = (long)(deadline - now);
    tv.tv_usec = 0;
#ifdef _WIN32
    int ready = select(0, &rfds, NULL, NULL, &tv);
#else
    int ready = select(c + 1, &rfds, NULL, NULL, &tv);
#endif
    if (ready <= 0) break;
    int n = recv(c, buf + len, (int)(MAX_LINE - 1 - len), 0);
    if (n <= 0) break;
    len += (size_t)n;
    if (memchr(buf, '\n', len)) { got_line = 1; break; }
  }
  if (!got_line) { close_sock(c); free(buf); return; }
  char *nl = memchr(buf, '\n', len);
  len = (size_t)(nl - buf);
  if (len && buf[len - 1] == '\r') len--;
  int id = -1;
  lock();
  for (int i = 0; i < MAX_CONNS; i++)
    if (!conn_used[i]) { conn_used[i] = 1; conns[i] = c; id = i; break; }
  unlock();
  if (id < 0) close_sock(c);
  else ol_push_event(EV_CLI, id, buf, len, 0);
  free(buf);
}

typedef struct { sock_t c; } serve_arg_t;

#ifdef _WIN32
static DWORD WINAPI serve_thread(LPVOID p) {
  serve_arg_t *a = (serve_arg_t *)p;
  sock_t c = a->c;
  free(a);
  serve(c);
  lock(); active_readers--; unlock();
  return 0;
}

static DWORD WINAPI acceptor(LPVOID p) {
  (void)p;
  for (;;) {
    sock_t c = accept(srv, NULL, NULL);
    if (c == BAD_SOCK) break;
    lock();
    int allow = active_readers < MAX_CONNS;
    if (allow) active_readers++;
    unlock();
    if (!allow) { close_sock(c); continue; }
    serve_arg_t *a = malloc(sizeof *a);
    if (!a) { lock(); active_readers--; unlock(); close_sock(c); continue; }
    a->c = c;
    HANDLE th = CreateThread(NULL, 0, serve_thread, a, 0, NULL);
    if (th) CloseHandle(th);
    else { free(a); lock(); active_readers--; unlock(); close_sock(c); }
  }
  return 0;
}
#else
static void *serve_thread(void *p) {
  serve_arg_t *a = (serve_arg_t *)p;
  sock_t c = a->c;
  free(a);
  serve(c);
  lock(); active_readers--; unlock();
  return NULL;
}

static void *acceptor(void *p) {
  (void)p;
  for (;;) {
    sock_t c = accept(srv, NULL, NULL);
    if (c == BAD_SOCK) break;
    lock();
    int allow = active_readers < MAX_CONNS;
    if (allow) active_readers++;
    unlock();
    if (!allow) { close_sock(c); continue; }
    serve_arg_t *a = malloc(sizeof *a);
    if (!a) { lock(); active_readers--; unlock(); close_sock(c); continue; }
    a->c = c;
    pthread_t th;
    if (pthread_create(&th, NULL, serve_thread, a) == 0) pthread_detach(th);
    else { free(a); lock(); active_readers--; unlock(); close_sock(c); }
  }
  return NULL;
}
#endif

/* listens on 127.0.0.1, a port the OS picks; returns it */
value ol_cli_start(value unit) {
  CAMLparam1(unit);
  if (srv != BAD_SOCK) caml_failwith("the command line is already listening");
#ifdef _WIN32
  static int ready = 0;
  if (!ready) {
    WSADATA w;
    WSAStartup(MAKEWORD(2, 2), &w);
    InitializeCriticalSection(&lk);
    ready = 1;
  }
#endif
  srv = socket(AF_INET, SOCK_STREAM, 0);
  if (srv == BAD_SOCK) caml_failwith("socket");
  no_inherit(srv);
  struct sockaddr_in a;
  memset(&a, 0, sizeof a);
  a.sin_family = AF_INET;
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  a.sin_port = 0;
  if (bind(srv, (struct sockaddr *)&a, sizeof a) != 0 || listen(srv, 8) != 0) {
    close_sock(srv);
    srv = BAD_SOCK;
    caml_failwith("bind");
  }
  socklen_t al = sizeof a;
  getsockname(srv, (struct sockaddr *)&a, &al);
#ifdef _WIN32
  CloseHandle(CreateThread(NULL, 0, acceptor, NULL, 0, NULL));
#else
  pthread_t th;
  pthread_create(&th, NULL, acceptor, NULL);
  pthread_detach(th);
#endif
  CAMLreturn(Val_int(ntohs(a.sin_port)));
}

typedef struct {
  sock_t c;
  char *buf;
  size_t len;
} reply_job_t;

static void send_and_close(sock_t c, const char *p, size_t left) {
  while (left > 0) {
    int n = send(c, p, (int)(left > 65536 ? 65536 : left), MSG_NOSIGNAL);
    if (n <= 0) break;
    p += n;
    left -= (size_t)n;
  }
  close_sock(c);
}

#ifdef _WIN32
static DWORD WINAPI reply_thread(LPVOID arg) {
  reply_job_t *j = (reply_job_t *)arg;
  send_and_close(j->c, j->buf, j->len);
  free(j->buf);
  free(j);
  return 0;
}
#else
static void *reply_thread(void *arg) {
  reply_job_t *j = (reply_job_t *)arg;
  send_and_close(j->c, j->buf, j->len);
  free(j->buf);
  free(j);
  return NULL;
}
#endif

/* OS CSPRNG: 16 random bytes as 32 lowercase hex characters. */
value ol_cli_random_hex(value unit) {
  CAMLparam1(unit);
  unsigned char raw[16];
  int ok = 0;
#ifdef _WIN32
  typedef BOOLEAN (WINAPI *rtl_gen_random_t)(PVOID, ULONG);
  HMODULE adv = LoadLibraryA("advapi32.dll");
  if (adv) {
    rtl_gen_random_t fn = (rtl_gen_random_t)(void *)GetProcAddress(adv, "SystemFunction036");
    if (fn && fn(raw, (ULONG)sizeof raw)) ok = 1;
    FreeLibrary(adv);
  }
#else
  int fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
  if (fd >= 0) {
    size_t got = 0;
    while (got < sizeof raw) {
      ssize_t n = read(fd, raw + got, sizeof raw - got);
      if (n <= 0) break;
      got += (size_t)n;
    }
    close(fd);
    ok = (got == sizeof raw);
  }
#endif
  if (!ok) caml_failwith("OS random source unavailable");
  static const char hex[] = "0123456789abcdef";
  char out[33];
  for (int i = 0; i < 16; i++) {
    out[2 * i] = hex[raw[i] >> 4];
    out[2 * i + 1] = hex[raw[i] & 0xf];
  }
  out[32] = 0;
  CAMLreturn(caml_copy_string(out));
}

/* the answer to a connection's request; written off the UI thread, then closed */
value ol_cli_reply(value vid, value text) {
  intnat lid = Long_val(vid); /* an int of OCaml: no narrowing before the range check */
  int id = lid >= 0 && lid < MAX_CONNS ? (int)lid : -1;
  if (id < 0 || id >= MAX_CONNS) return Val_unit;
  lock();
  sock_t c = conn_used[id] ? conns[id] : BAD_SOCK;
  conn_used[id] = 0;
  unlock();
  if (c == BAD_SOCK) return Val_unit;
  size_t len = caml_string_length(text);
  reply_job_t *j = malloc(sizeof *j);
  char *copy = len > 0 ? malloc(len) : NULL;
  if (!j || (len > 0 && !copy)) {
    free(copy);
    free(j);
    close_sock(c);
    return Val_unit;
  }
  if (len > 0) memcpy(copy, String_val(text), len);
  j->c = c; j->buf = copy; j->len = len;
#ifdef _WIN32
  HANDLE th = CreateThread(NULL, 0, reply_thread, j, 0, NULL);
  if (th) CloseHandle(th);
  else { send_and_close(j->c, j->buf, j->len); free(j->buf); free(j); }
#else
  pthread_t th;
  if (pthread_create(&th, NULL, reply_thread, j) == 0) pthread_detach(th);
  else { send_and_close(j->c, j->buf, j->len); free(j->buf); free(j); }
#endif
  return Val_unit;
}
