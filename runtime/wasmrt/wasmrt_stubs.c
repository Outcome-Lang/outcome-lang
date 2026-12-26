/* C stubs binding the part of wasmtime's C API the Wasm backend's runtime
   uses (TRUSTED: listed in docs/archive/research/wasm_backend.md, "Trusted
   surface"). Built against $WASMTIME_DIR (/opt/wasmtime in docker/wasmrt)
   when dune sees that variable; otherwise every stub reports wasmtime
   unavailable and nothing else here is compiled.

   Objects:
   - one engine per process (Cranelift, opt-level speed), made on first use
     and never freed;
   - a module: a custom block holding a wasmtime_module_t*, freed by its
     finalizer;
   - an instance: a custom block holding its own store (one store per
     instance), the instance, and its exported memory "memory" if any; the
     finalizer deletes the store (and with it the instance);
   - a function: a custom block holding a wasmtime_func_t and its checked
     signature (only i32/i64 parameters, at most one i32/i64 result). It is
     only valid in its instance's store: the OCaml side (wasmrt.ml) keeps
     the instance beside it and passes both.

   Calls use wasmtime_func_call_unchecked, which is only sound when the
   arguments match the function's type: ol_wasm_func checks the type once
   (wasmtime_func_type) and records it, and ol_wasm_call writes exactly the
   recorded kinds. A trap or any error returns None (a bail); the message is
   kept for ol_wasm_last_error. Modules have no imports, so Wasm code never
   calls back into OCaml; the OCaml runtime lock is held during calls (ticks
   are short) and released only while a module is compiled.

   Limits (a module is treated as hostile: a compiler bug or a planted
   file must not take the host down):
   - the engine accepts only the Wasm features the compiler emits (the MVP,
     bulk memory, multi-value); every other proposal is off;
   - every store is limited: one instance, one linear memory of at most
     max_memory bytes (never unlimited), no tables;
   - every call has an epoch deadline. If the thread that advances the
     epoch cannot be started, or the process is a fork()ed child (which
     does not inherit that thread), every entry point fails: no call ever
     runs without a working deadline;
   - an instance belongs to the OCaml domain that made it: a call from
     another domain is refused (two domains in one store is a data race in
     wasmtime). */

#define CAML_NAME_SPACE
#include <string.h>
#include <stdint.h>
#include <caml/mlvalues.h>
#include <caml/memory.h>
#include <caml/alloc.h>
#include <caml/custom.h>
#include <caml/fail.h>
#include <caml/bigarray.h>
#if defined(__GLIBC__)
#include <malloc.h>
#elif defined(__APPLE__)
#include <malloc/malloc.h>
#elif defined(_WIN32)
#include <malloc.h>
#endif

static inline void trim_native_heap(void)
{
#if defined(__GLIBC__)
  malloc_trim(0);
#elif defined(__APPLE__)
  malloc_zone_pressure_relief(NULL, 0);
#elif defined(_WIN32)
  _heapmin();
#endif
}
#include <caml/signals.h>
#include <caml/version.h>
#if OCAML_VERSION >= 50000
#include <caml/domain_state.h>
#define OL_DOMAIN_ID() ((int) Caml_state->id)
#else
#define OL_DOMAIN_ID() 0
#endif

#ifndef Val_none
#define Val_none Val_int(0)
#endif

#if defined(_MSC_VER)
static __declspec(thread) char last_error[4096] = "";
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L && !defined(__STDC_NO_THREADS__)
static _Thread_local char last_error[4096] = "";
#else
static __thread char last_error[4096] = "";
#endif

/* last_error := what ^ msg (truncated) */
static void set_error(const char *what, const char *msg, size_t len)
{
  size_t w = strlen(what);
  if (w > 200) w = 200;
  memcpy(last_error, what, w);
  size_t room = sizeof(last_error) - 1 - w;
  if (len > room) {
    /* The cause follows the backtrace: preserve it when the trace is long. */
    size_t head = room / 2, tail = room - head - 5;
    memcpy(last_error + w, msg, head);
    memcpy(last_error + w + head, " ... ", 5);
    memcpy(last_error + w + head + 5, msg + len - tail, tail);
    last_error[w + room] = 0;
  } else {
    memcpy(last_error + w, msg, len);
    last_error[w + len] = 0;
  }
}

/* a one-field block with tag [tag] holding v: Ok v (0), Error v (1), Some v (0) */
static value block1(int tag, value v)
{
  CAMLparam1(v);
  CAMLlocal1(r);
  r = caml_alloc_small(1, tag);
  Field(r, 0) = v;
  CAMLreturn(r);
}

/* Error last_error */
static value result_error_msg(void)
{
  CAMLparam0();
  CAMLlocal1(s);
  s = caml_copy_string(last_error);
  CAMLreturn(block1(1, s));
}

/* unit -> string: the message of the last failed call */
CAMLprim value ol_wasm_last_error(value unit)
{
  return caml_copy_string(last_error);
}

/* ---- byte views (any char bigarray: an instance's memory view, or a
   test's buffer); built with or without wasmtime ---- */

/* view -> pos -> string -> bool: the string's bytes at pos; false (nothing
   written) if any would fall outside the view. No OCaml allocation. */
CAMLprim value ol_wasm_view_blit(value vv, value vp, value s)
{
  intnat p = Long_val(vp);
  uintnat n = (uintnat) Caml_ba_array_val(vv)->dim[0];
  size_t l = caml_string_length(s);
  if (p < 0 || (uintnat) p > n || l > n - (uintnat) p) return Val_false;
  memcpy((uint8_t *) Caml_ba_data_val(vv) + p, String_val(s), l);
  return Val_true;
}

/* view -> pos -> len -> string: a copy of [pos, pos+len). The caller has
   checked the range (wasmio.ml does, before calling); out of range gives
   "" rather than reading outside. */
CAMLprim value ol_wasm_view_sub(value vv, value vp, value vl)
{
  CAMLparam3(vv, vp, vl);
  CAMLlocal1(s);
  intnat p = Long_val(vp), l = Long_val(vl);
  uintnat n = (uintnat) Caml_ba_array_val(vv)->dim[0];
  if (p < 0 || l < 0 || (uintnat) p > n || (uintnat) l > n - (uintnat) p) CAMLreturn(caml_alloc_string(0));
  s = caml_alloc_string(l);
  /* the view's data is outside the OCaml heap: the allocation did not move it */
  memcpy(Bytes_val(s), (uint8_t *) Caml_ba_data_val(vv) + p, l);
  CAMLreturn(s);
}

/* view -> pos -> string -> bool: whether the bytes of [pos, pos+len(s)) of
   the view are the string's (false when that range is not inside it). */
CAMLprim value ol_wasm_view_eq(value vv, value vp, value s)
{
  intnat p = Long_val(vp);
  uintnat n = (uintnat) Caml_ba_array_val(vv)->dim[0];
  size_t l = caml_string_length(s);
  if (p < 0 || (uintnat) p > n || l > n - (uintnat) p) return Val_false;
  return Val_bool(memcmp((uint8_t *) Caml_ba_data_val(vv) + p, String_val(s), l) == 0);
}

/* ---- who can write a path ---- */

#ifdef _WIN32
#include <windows.h>
#include <aclapi.h>
#include <sddl.h>
#include <caml/osdeps.h>

/* this user, the system, the administrators, or Windows' own installer */
static int operator_sid(PSID sid, PSID me)
{
  static const char installer[] = "S-1-5-80-956008885-3418522649-1831038044-1853292631-2271478464";
  char *name = NULL;
  int same = 0;
  if (EqualSid(sid, me) || IsWellKnownSid(sid, WinLocalSystemSid) || IsWellKnownSid(sid, WinBuiltinAdministratorsSid))
    return 1;
  if (ConvertSidToStringSidA(sid, &name)) { same = strcmp(name, installer) == 0; LocalFree(name); }
  return same;
}

static int private_path(const wchar_t *path)
{
  HANDLE token;
  union { TOKEN_USER user; char room[256]; } me;
  DWORD got;
  PSID owner = NULL;
  PACL acl = NULL;
  PSECURITY_DESCRIPTOR sd = NULL;
  int ok = 0;
  if (!OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &token)) return 0;
  BOOL known = GetTokenInformation(token, TokenUser, &me, sizeof(me), &got);
  CloseHandle(token);
  if (!known) return 0;
  if (GetNamedSecurityInfoW((LPWSTR) path, SE_FILE_OBJECT, OWNER_SECURITY_INFORMATION | DACL_SECURITY_INFORMATION,
                            &owner, NULL, &acl, NULL, &sd) != ERROR_SUCCESS) return 0;
  /* no list at all lets everyone in */
  if (owner != NULL && acl != NULL && operator_sid(owner, me.user.User.Sid)) {
    const ACCESS_MASK writes = FILE_WRITE_DATA | FILE_APPEND_DATA | FILE_DELETE_CHILD | DELETE | WRITE_DAC | WRITE_OWNER
      | GENERIC_WRITE | GENERIC_ALL;
    ok = 1;
    for (DWORD k = 0; ok && k < acl->AceCount; k++) {
      ACE_HEADER *ace;
      if (!GetAce(acl, k, (void **) &ace)) { ok = 0; break; }
      if (ace->AceFlags & INHERIT_ONLY_ACE) continue;
      if (ace->AceType == ACCESS_DENIED_ACE_TYPE) continue;
      if (ace->AceType != ACCESS_ALLOWED_ACE_TYPE) { ok = 0; break; } /* one this does not read */
      ACCESS_ALLOWED_ACE *a = (ACCESS_ALLOWED_ACE *) ace;
      if ((a->Mask & writes) && !operator_sid((PSID) &a->SidStart, me.user.User.Sid)) ok = 0;
    }
  }
  LocalFree(sd);
  return ok;
}
#endif

/* string -> bool: Windows only: the path belongs to this user, the system or
   the administrators, and its access list lets no one else change it (true
   elsewhere: wasmrt.ml reads the owner and mode itself) */
CAMLprim value ol_wasm_private_path(value path)
{
#ifdef _WIN32
  wchar_t *w = caml_stat_strdup_to_utf16(String_val(path));
  int ok = private_path(w);
  caml_stat_free(w);
  return Val_bool(ok);
#else
  (void) path;
  return Val_true;
#endif
}

#ifdef HAVE_WASMTIME

#include <wasmtime.h>

#ifdef _WIN32
#include <windows.h>
#else
#include <pthread.h>
#include <time.h>
#endif
#include <stdlib.h>

/* The process's engine, made once (pthread_once: domains may race), with
   epoch interruption on: a detached thread advances the engine's epoch
   every EPOCH_MS milliseconds, and every call sets its deadline that many
   epochs ahead (ol_wasm_call), so a call running past its time limit traps
   (a bail) instead of hanging the tick.

   Without the ticker no deadline ever arrives, so the engine exists only
   together with a started ticker: when either cannot be made, [engine]
   stays NULL and get_engine raises, every time. A fork()ed child keeps the
   engine's memory but not the ticker thread: [ticker_lost] is set in the
   child (pthread_atfork) and every entry point then refuses. (The runtime
   does not fork without exec; this is so that a future one fails closed
   instead of hanging.) OL_WASM_FAULT_TICKER=1 makes the ticker fail to
   start, for the test of that path (runtime/test/wasm_limits.ml): it can
   only make the engine unavailable. */
#define EPOCH_MS 10
static wasm_engine_t *engine = NULL;
static volatile int ticker_lost = 0;
static volatile int64_t g_epoch = 1;

static inline uint64_t load_epoch(void)
{
#ifdef _WIN32
  return (uint64_t) InterlockedCompareExchange64(&g_epoch, 0, 0);
#else
  return (uint64_t) __atomic_load_n(&g_epoch, __ATOMIC_ACQUIRE);
#endif
}

static inline void bump_epoch(void)
{
#ifdef _WIN32
  InterlockedIncrement64(&g_epoch);
#else
  __atomic_add_fetch(&g_epoch, 1, __ATOMIC_RELEASE);
#endif
}

#ifdef _WIN32
static INIT_ONCE engine_once = INIT_ONCE_STATIC_INIT;
#else
static pthread_once_t engine_once = PTHREAD_ONCE_INIT;
#endif

#ifdef _WIN32
static DWORD WINAPI epoch_ticker(LPVOID arg)
#else
static void *epoch_ticker(void *arg)
#endif
{
#ifndef _WIN32
  struct timespec ts = { 0, EPOCH_MS * 1000000L };
#endif
  (void)arg;
  for (;;) {
#ifdef _WIN32
    Sleep(EPOCH_MS);
#else
    nanosleep(&ts, NULL);
#endif
    bump_epoch();
    wasmtime_engine_increment_epoch(engine);
  }
#ifdef _WIN32
  return 0;
#else
  return NULL;
#endif
}

#ifndef _WIN32
static void ticker_forked(void) { ticker_lost = 1; }
#endif

static void make_engine(void)
{
  wasm_config_t *cfg = wasm_config_new();
  if (cfg == NULL) return;
  /* Compile one function at a time. Admission builders have bounded memory;
     parallel Cranelift workers multiply their temporary working sets even
     when the container has only one CPU. Generated code is unchanged. */
  wasmtime_config_parallel_compilation_set(cfg, false);
  wasmtime_config_cranelift_opt_level_set(cfg, WASMTIME_OPT_LEVEL_SPEED);
  wasmtime_config_epoch_interruption_set(cfg, true);
  /* Only what the compiler emits (oc_core's [instr]: the MVP, memory.copy
     and memory.fill, block types): a module using anything else does not
     validate, so the parts of Cranelift and of the runtime behind it are
     never reached. Dependent proposals are turned off before what they
     need. Those added since version 37 are set where the header has them. */
  wasmtime_config_wasm_threads_set(cfg, false);
  wasmtime_config_wasm_tail_call_set(cfg, false);
  wasmtime_config_wasm_stack_switching_set(cfg, false);
#if defined(WASMTIME_VERSION_MAJOR) && WASMTIME_VERSION_MAJOR >= 48
  wasmtime_config_wasm_exceptions_set(cfg, false);
  wasmtime_config_wasm_custom_page_sizes_set(cfg, false);
  wasmtime_config_wasm_branch_hinting_set(cfg, false);
  wasmtime_config_shared_memory_set(cfg, false);
#ifdef WASMTIME_FEATURE_COMPONENT_MODEL_ASYNC
  wasmtime_config_wasm_component_model_async_stackful_set(cfg, false);
  wasmtime_config_wasm_component_model_more_async_builtins_set(cfg, false);
  wasmtime_config_wasm_component_model_async_set(cfg, false);
#endif
#ifdef WASMTIME_FEATURE_COMPONENT_MODEL
  wasmtime_config_wasm_component_model_map_set(cfg, false);
  wasmtime_config_concurrency_support_set(cfg, false);
  wasmtime_config_wasm_component_model_set(cfg, false);
#endif
#endif
  wasmtime_config_wasm_gc_set(cfg, false);
  wasmtime_config_wasm_function_references_set(cfg, false);
  wasmtime_config_wasm_reference_types_set(cfg, false);
#if defined(WASMTIME_VERSION_MAJOR) && WASMTIME_VERSION_MAJOR >= 48
  wasmtime_config_gc_support_set(cfg, false);
#endif
  wasmtime_config_wasm_relaxed_simd_set(cfg, false);
  wasmtime_config_wasm_simd_set(cfg, false);
  wasmtime_config_wasm_multi_memory_set(cfg, false);
  wasmtime_config_wasm_memory64_set(cfg, false);
  wasmtime_config_wasm_wide_arithmetic_set(cfg, false);
  wasmtime_config_wasm_bulk_memory_set(cfg, true);
  wasmtime_config_wasm_multi_value_set(cfg, true);
  wasm_engine_t *e = wasm_engine_new_with_config(cfg); /* takes cfg */
  if (e == NULL) return;
  const char *fault = getenv("OL_WASM_FAULT_TICKER");
  int started = 0;
  engine = e; /* the ticker reads it */
  if (fault == NULL || fault[0] != '1') {
#ifdef _WIN32
    HANDLE ticker = CreateThread(NULL, 0, epoch_ticker, NULL, 0, NULL);
    if (ticker) { CloseHandle(ticker); started = 1; }
#else
    pthread_t t;
    pthread_attr_t a;
    if (pthread_attr_init(&a) == 0) {
      if (pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED) == 0
          && pthread_create(&t, &a, epoch_ticker, NULL) == 0)
        started = 1;
      pthread_attr_destroy(&a);
    }
#endif
  }
  if (!started) { engine = NULL; wasm_engine_delete(e); return; }
#ifndef _WIN32
  pthread_atfork(NULL, NULL, ticker_forked);
#endif
}

#ifdef _WIN32
static BOOL CALLBACK make_engine_once(PINIT_ONCE once, PVOID parameter, PVOID *context)
{
  (void)once; (void)parameter; (void)context;
  make_engine();
  return TRUE; /* once, whatever the outcome: get_engine checks [engine] */
}
#endif

/* the engine, or an OCaml Failure: call it before taking any resource */
static wasm_engine_t *get_engine(void)
{
#ifdef _WIN32
  InitOnceExecuteOnce(&engine_once, make_engine_once, NULL, NULL);
#else
  pthread_once(&engine_once, make_engine);
  if (engine == NULL)
    caml_failwith("wasmtime: cannot start epoch timer");
#endif
  if (engine == NULL || ticker_lost)
    caml_failwith("wasmtime: no engine with a running epoch timer (calls would have no time limit)");
  return engine;
}

/* records a wasmtime error's message, and frees the error */
static void take_error(const char *what, wasmtime_error_t *err)
{
  wasm_byte_vec_t m;
  wasmtime_error_message(err, &m);
  set_error(what, m.data, m.size);
  wasm_byte_vec_delete(&m);
  wasmtime_error_delete(err);
}

/* records a trap's message, and frees the trap */
static void take_trap(const char *what, wasm_trap_t *trap)
{
  wasm_byte_vec_t m;
  wasm_trap_message(trap, &m);
  set_error(what, m.data, m.size);
  wasm_byte_vec_delete(&m);
  wasm_trap_delete(trap);
}

/* ---- modules ---- */

#define Module_val(v) (*((wasmtime_module_t **) Data_custom_val(v)))

static void module_finalize(value v)
{
  if (Module_val(v) != NULL) {
    wasmtime_module_delete(Module_val(v));
    Module_val(v) = NULL;
    trim_native_heap();
  }
}

static struct custom_operations module_ops = {
  "ol.wasmrt.module", module_finalize, custom_compare_default, custom_hash_default,
  custom_serialize_default, custom_deserialize_default, custom_compare_ext_default, custom_fixed_length_default
};

static value alloc_module(wasmtime_module_t *m)
{
  /* Report native JIT code weight so OCaml GC collects dead modules promptly. */
  value v = caml_alloc_custom(&module_ops, sizeof(wasmtime_module_t *), 1024 * 1024, 64 * 1024 * 1024);
  Module_val(v) = m;
  return v;
}

/* unit -> bool: built against wasmtime */
CAMLprim value ol_wasm_available(value unit) { return Val_true; }

/* unit -> string: wasmtime's version */
CAMLprim value ol_wasm_version(value unit) { return caml_copy_string(WASMTIME_VERSION); }

/* string (a Wasm binary) -> (module, string) result: validates and compiles */
CAMLprim value ol_wasm_module_new(value bytes)
{
  CAMLparam1(bytes);
  CAMLlocal1(m);
  wasmtime_module_t *mod = NULL;
  wasm_engine_t *e = get_engine(); /* may raise: nothing is held yet */
  size_t n = caml_string_length(bytes);
  /* Cranelift takes seconds on a large module: compile a copy of the bytes
     with the runtime lock released, so other OCaml threads and domains (and
     their collections) go on. Nothing of the OCaml heap is touched in
     between; the module has no imports, so nothing calls back. */
  uint8_t *copy = malloc(n ? n : 1);
  if (copy == NULL) { set_error("compile: ", "out of memory", 13); CAMLreturn(result_error_msg()); }
  memcpy(copy, String_val(bytes), n);
  caml_enter_blocking_section();
  wasmtime_error_t *err = wasmtime_module_new(e, copy, n, &mod);
  caml_leave_blocking_section();
  free(copy);
  /* Release Cranelift's temporary native compilation arenas back to the OS. */
  trim_native_heap();
  if (err != NULL) { take_error("compile: ", err); CAMLreturn(result_error_msg()); }
  m = alloc_module(mod);
  CAMLreturn(block1(0, m));
}

/* module -> string option: the module's precompiled native artifact */
CAMLprim value ol_wasm_module_serialize(value m)
{
  CAMLparam1(m);
  CAMLlocal1(s);
  wasm_byte_vec_t out;
  wasmtime_error_t *err = wasmtime_module_serialize(Module_val(m), &out);
  if (err != NULL) { take_error("serialize: ", err); CAMLreturn(Val_none); }
  s = caml_alloc_initialized_string(out.size, out.data);
  wasm_byte_vec_delete(&out);
  CAMLreturn(block1(0, s));
}

/* string (an artifact ol_wasm_module_serialize made) -> (module, string)
   result. UNSAFE on any other bytes: wasmtime checks the artifact was made
   by this version with a compatible configuration, not the machine code in
   it. The only caller (wasmrt.ml, [Cache]) passes bytes it has read whole
   from a file it accepts (owner, mode) and whose SHA-256 it has just
   checked; there is deliberately no variant that maps a file by path
   (checking a file and then mapping it by name are two different reads). */
CAMLprim value ol_wasm_module_deserialize(value bytes, value voff)
{
  CAMLparam2(bytes, voff);
  CAMLlocal1(m);
  wasmtime_module_t *mod = NULL;
  wasm_engine_t *e = get_engine(); /* may raise: nothing is held yet */
  intnat off = Long_val(voff);
  size_t n = caml_string_length(bytes);
  if (off < 0 || (size_t) off > n) { set_error("deserialize: ", "bad offset", 10); CAMLreturn(result_error_msg()); }
  /* the artifact is the bytes from [off] on (after the cache's header) */
  wasmtime_error_t *err =
    wasmtime_module_deserialize(e, (const uint8_t *) String_val(bytes) + off, n - (size_t) off, &mod);
  if (err != NULL) { take_error("deserialize: ", err); CAMLreturn(result_error_msg()); }
  m = alloc_module(mod);
  CAMLreturn(block1(0, m));
}

/* ---- instances ---- */

/* A call's time limit is on the CPU time of its thread: on a busy machine a
   call can wait for the processor longer than it computes, and stopping it for
   that would let one program fail another's requests. The epochs count wall
   time, so when a call's epochs are up, [call_late] looks at what it computed:
   it goes on for what is left of its limit, and in any case ends after
   LATE_FACTOR times the limit. The clock is read only when the epoch changed. */
#define LATE_FACTOR 10
typedef struct {
  uint64_t limit; /* epochs a call may compute */
  uint64_t began; /* g_epoch, and */
  int64_t cpu;    /* the thread's CPU milliseconds, when the deadline was set */
} call_time_t;

static int64_t thread_cpu_ms(void)
{
#ifdef _WIN32
  FILETIME made, ended, kernel, user;
  if (!GetThreadTimes(GetCurrentThread(), &made, &ended, &kernel, &user)) return -1;
  uint64_t k = ((uint64_t) kernel.dwHighDateTime << 32) | kernel.dwLowDateTime;
  uint64_t u = ((uint64_t) user.dwHighDateTime << 32) | user.dwLowDateTime;
  return (int64_t) ((k + u) / 10000);
#else
  struct timespec t;
  if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) != 0) return -1;
  return (int64_t) t.tv_sec * 1000 + t.tv_nsec / 1000000;
#endif
}

static wasmtime_error_t *call_late(wasmtime_context_t *ctx, void *data, uint64_t *more,
                                   wasmtime_update_deadline_kind_t *kind)
{
  call_time_t *t = data;
  int64_t now = thread_cpu_ms();
  (void) ctx;
  if (now >= 0 && t->cpu >= 0 && load_epoch() - t->began < LATE_FACTOR * t->limit) {
    uint64_t used = (uint64_t) (now - t->cpu) / EPOCH_MS;
    if (used + 1 < t->limit) {
      *more = t->limit - used - 1;
      *kind = WASMTIME_UPDATE_DEADLINE_CONTINUE;
      return NULL;
    }
  }
  return wasmtime_error_new("interrupt: the call ran past its time limit");
}

typedef struct {
  wasmtime_store_t *store;
  wasmtime_context_t *ctx;
  wasmtime_instance_t inst;
  wasmtime_memory_t mem;
  int has_mem;
  int owner;           /* the OCaml domain that made it: the only one that may use it */
  uint64_t deadline;   /* epochs each call may run (EPOCH_MS each) */
  uint64_t last_epoch; /* g_epoch when deadline was last refreshed */
  call_time_t *time;   /* what call_late looks at; the store frees it */
} inst_t;

static inline void refresh_epoch(inst_t *i)
{
  uint64_t ep = load_epoch();
  if (i->deadline <= 2 || i->last_epoch != ep) {
    wasmtime_context_set_epoch_deadline(i->ctx, i->deadline);
    i->last_epoch = ep;
    i->time->limit = i->deadline;
    i->time->began = ep;
    i->time->cpu = thread_cpu_ms();
  }
}

/* the instance may be used here and now: it lives, this is its domain, and
   the epoch ticker runs (not a fork()ed child) */
#define INST_OK(i) ((i)->store != NULL && (i)->owner == OL_DOMAIN_ID() && !ticker_lost)

#define Inst_val(v) ((inst_t *) Data_custom_val(v))

static void inst_finalize(value v)
{
  inst_t *i = Inst_val(v);
  if (i->store != NULL) {
    wasmtime_store_delete(i->store);
    i->store = NULL;
    trim_native_heap();
  }
}

static struct custom_operations inst_ops = {
  "ol.wasmrt.instance", inst_finalize, custom_compare_default, custom_hash_default,
  custom_serialize_default, custom_deserialize_default, custom_compare_ext_default, custom_fixed_length_default
};

/* epochs for a time limit in milliseconds (0: no limit, in practice) */
static uint64_t deadline_of_ms(intnat ms)
{
  if (ms <= 0) return UINT64_MAX / 4;
  return (uint64_t) (ms + EPOCH_MS - 1) / EPOCH_MS + 1;
}

/* module -> max_memory -> timeout_ms -> (instance, string) result: a new
   store, the module instantiated in it with no imports, and its export
   "memory" if it has one. The store holds one instance with at most one
   linear memory, which may grow to at most max_memory bytes (memory.grow
   past it returns -1; max_memory <= 0 is refused: there is no unlimited
   store), and no table. Each call (and the start function) fails after
   about timeout_ms milliseconds of CPU time, or ten times that of wall time
   (<= 0: no limit). */
CAMLprim value ol_wasm_instantiate(value m, value vmax, value vms)
{
  CAMLparam3(m, vmax, vms);
  CAMLlocal1(v);
  wasm_engine_t *e = get_engine(); /* may raise: nothing is held yet */
  if (Long_val(vmax) <= 0) {
    set_error("instantiate: ", "the memory limit must be positive", 33);
    CAMLreturn(result_error_msg());
  }
  wasmtime_store_t *store = wasmtime_store_new(e, NULL, NULL);
  if (store == NULL) { set_error("instantiate: ", "no store", 8); CAMLreturn(result_error_msg()); }
  wasmtime_context_t *ctx = wasmtime_store_context(store);
  /* memory bytes, table elements, instances, tables, memories */
  wasmtime_store_limiter(store, (int64_t) Long_val(vmax), 0, 1, 0, 1);
  uint64_t deadline = deadline_of_ms(Long_val(vms));
  call_time_t *time = malloc(sizeof(call_time_t));
  if (time == NULL) { wasmtime_store_delete(store); caml_raise_out_of_memory(); }
  time->limit = deadline;
  time->began = load_epoch();
  time->cpu = thread_cpu_ms();
  wasmtime_store_epoch_deadline_callback(store, call_late, time, free);
  wasmtime_context_set_epoch_deadline(ctx, deadline);
  wasmtime_instance_t inst;
  wasm_trap_t *trap = NULL;
  wasmtime_error_t *err = wasmtime_instance_new(ctx, Module_val(m), NULL, 0, &inst, &trap);
  if (err != NULL) { take_error("instantiate: ", err); wasmtime_store_delete(store); CAMLreturn(result_error_msg()); }
  if (trap != NULL) { take_trap("instantiate (start trapped): ", trap); wasmtime_store_delete(store); CAMLreturn(result_error_msg()); }
  wasmtime_memory_t mem;
  int has_mem = 0;
  size_t held = 0;
  wasmtime_extern_t item;
  if (wasmtime_instance_export_get(ctx, &inst, "memory", 6, &item)) {
    if (item.kind == WASMTIME_EXTERN_MEMORY) { mem = item.of.memory; has_mem = 1; held = wasmtime_memory_data_size(ctx, &mem); }
    else wasmtime_extern_delete(&item);
  }
  /* the collector is told of the linear memory the block keeps alive (its
     size now), so unreachable instances are collected before they pile up */
  v = caml_alloc_custom_mem(&inst_ops, sizeof(inst_t), held);
  inst_t *i = Inst_val(v);
  i->store = store;
  i->ctx = ctx;
  i->inst = inst;
  i->has_mem = has_mem;
  if (has_mem) i->mem = mem;
  i->owner = OL_DOMAIN_ID();
  i->deadline = deadline;
  i->last_epoch = 0;
  i->time = time;
  CAMLreturn(block1(0, v));
}

CAMLprim value ol_wasm_instance_free(value vi)
{
  inst_t *i = Inst_val(vi);
  if (i->store != NULL) {
    wasmtime_store_delete(i->store);
    i->store = NULL;
    i->ctx = NULL;
    i->has_mem = 0;
    trim_native_heap();
  }
  return Val_unit;
}

/* ---- functions ---- */

#define MAXP 8
typedef struct {
  wasmtime_func_t f;
  int np, nr;
  char pk[MAXP]; /* 'i' (i32) or 'I' (i64) per parameter */
  char rk;       /* the result's kind, if nr = 1 */
} fn_t;

#define Fn_val(v) ((fn_t *) Data_custom_val(v))

static struct custom_operations fn_ops = {
  "ol.wasmrt.func", custom_finalize_default, custom_compare_default, custom_hash_default,
  custom_serialize_default, custom_deserialize_default, custom_compare_ext_default, custom_fixed_length_default
};

static int kind_char(const wasm_valtype_t *t)
{
  switch (wasm_valtype_kind(t)) {
  case WASM_I32: return 'i';
  case WASM_I64: return 'I';
  default: return 0;
  }
}

/* instance -> name -> signature -> (func, string) result. The signature is
   the parameter kinds, a colon, and the result kind (at most one): 'i' for
   i32 and 'I' for i64, e.g. "i:" for setup(i32), ":i" for tick() -> i32.
   The export must be a function of exactly that type. */
CAMLprim value ol_wasm_func(value vi, value name, value sig)
{
  CAMLparam3(vi, name, sig);
  CAMLlocal1(v);
  inst_t *i = Inst_val(vi);
  wasmtime_extern_t item;
  if (!INST_OK(i)) { set_error("func: ", "instance freed", 14); CAMLreturn(result_error_msg()); }
  if (!wasmtime_instance_export_get(i->ctx, &i->inst, String_val(name), caml_string_length(name), &item)) {
    set_error("func: no export ", String_val(name), caml_string_length(name));
    CAMLreturn(result_error_msg());
  }
  if (item.kind != WASMTIME_EXTERN_FUNC) {
    wasmtime_extern_delete(&item);
    set_error("func: not a function: ", String_val(name), caml_string_length(name));
    CAMLreturn(result_error_msg());
  }
  wasm_functype_t *ty = wasmtime_func_type(i->ctx, &item.of.func);
  const wasm_valtype_vec_t *ps = wasm_functype_params(ty);
  const wasm_valtype_vec_t *rs = wasm_functype_results(ty);
  char want[2 * MAXP + 4], got[2 * MAXP + 4];
  size_t n = 0;
  int ok = ps->size <= MAXP && rs->size <= 1;
  for (size_t k = 0; ok && k < ps->size; k++) { int c = kind_char(ps->data[k]); if (!c) ok = 0; else got[n++] = (char) c; }
  got[n++] = ':';
  for (size_t k = 0; ok && k < rs->size; k++) { int c = kind_char(rs->data[k]); if (!c) ok = 0; else got[n++] = (char) c; }
  got[n] = 0;
  size_t sl = caml_string_length(sig);
  if (sl >= sizeof(want)) ok = 0; else { memcpy(want, String_val(sig), sl); want[sl] = 0; }
  if (!ok || strcmp(want, got) != 0) {
    wasm_functype_delete(ty);
    set_error("func: signature differs: ", String_val(name), caml_string_length(name));
    CAMLreturn(result_error_msg());
  }
  v = caml_alloc_custom(&fn_ops, sizeof(fn_t), 0, 1);
  fn_t *f = Fn_val(v);
  f->f = item.of.func;
  f->np = (int) ps->size;
  f->nr = (int) rs->size;
  for (int k = 0; k < f->np; k++) f->pk[k] = got[k];
  f->rk = f->nr ? got[f->np + 1] : 0;
  wasm_functype_delete(ty);
  CAMLreturn(block1(0, v));
}

/* instance -> func -> int array -> int option: calls the function (of that
   instance) with the arguments, as many as it has parameters (an i32
   parameter gets the argument's low 32 bits). Some result (Some 0 when it
   has none; an i64 result outside OCaml's int range is None), or None when
   it trapped or failed. */
CAMLprim value ol_wasm_call(value vi, value vf, value args)
{
  inst_t *i = Inst_val(vi);
  fn_t *f = Fn_val(vf);
  wasmtime_val_raw_t raw[MAXP];
  if (!INST_OK(i) || (int) Wosize_val(args) != f->np) { set_error("call: ", "bad arguments", 13); return Val_none; }
  for (int k = 0; k < MAXP; k++) raw[k].i64 = 0;
  for (int k = 0; k < f->np; k++) {
    if (f->pk[k] == 'i') raw[k].i32 = (int32_t) Long_val(Field(args, k));
    else raw[k].i64 = (int64_t) Long_val(Field(args, k));
  }
  wasm_trap_t *trap = NULL;
  refresh_epoch(i);
  wasmtime_error_t *err = wasmtime_func_call_unchecked(i->ctx, &f->f, raw, MAXP, &trap);
  if (err != NULL) { take_error("call: ", err); return Val_none; }
  if (trap != NULL) { take_trap("trap: ", trap); return Val_none; }
  intnat r = 0;
  if (f->nr == 1) {
    if (f->rk == 'i') r = (intnat) raw[0].i32;
    else {
      int64_t x = raw[0].i64;
      if (x < (int64_t) Min_long || x > (int64_t) Max_long) { set_error("call: ", "i64 result out of range", 23); return Val_none; }
      r = (intnat) x;
    }
  }
  return block1(0, Val_long(r));
}

/* instance -> func -> int -> int: the fast path of ol_wasm_call for a
   function of type (i32) -> i32 (checked here against the type recorded
   at lookup; any other function gives -1): its result as an unsigned
   32-bit value (0 .. 2^32-1), or -1 when it trapped or failed (the
   message kept for ol_wasm_last_error, as ol_wasm_call does). No argument
   array, no option: no OCaml allocation at all ([@@noalloc] in
   wasmrt.ml; the module has no imports, so the call cannot reach OCaml). */
CAMLprim value ol_wasm_call1_i32(value vi, value vf, value va)
{
  inst_t *i = Inst_val(vi);
  fn_t *f = Fn_val(vf);
  wasmtime_val_raw_t raw[1];
  if (!INST_OK(i) || f->np != 1 || f->pk[0] != 'i' || f->nr != 1 || f->rk != 'i') {
    set_error("call1_i32: ", "not an (i32) -> i32 function", 28);
    return Val_long(-1);
  }
  raw[0].i64 = 0;
  raw[0].i32 = (int32_t) Long_val(va);
  wasm_trap_t *trap = NULL;
  refresh_epoch(i);
  wasmtime_error_t *err = wasmtime_func_call_unchecked(i->ctx, &f->f, raw, 1, &trap);
  if (err != NULL) { take_error("call: ", err); return Val_long(-1); }
  if (trap != NULL) { take_trap("trap: ", trap); return Val_long(-1); }
  return Val_long((intnat) (uint32_t) raw[0].i32);
}

/* ---- globals ---- */

typedef struct { wasmtime_global_t g; } glob_t;

#define Glob_val(v) ((glob_t *) Data_custom_val(v))

static struct custom_operations glob_ops = {
  "ol.wasmrt.global", custom_finalize_default, custom_compare_default, custom_hash_default,
  custom_serialize_default, custom_deserialize_default, custom_compare_ext_default, custom_fixed_length_default
};

/* instance -> name -> (global, string) result: the export [name], which
   must be a mutable i32 global. Valid only in its instance's store (the
   OCaml side keeps the instance beside it). */
CAMLprim value ol_wasm_global(value vi, value name)
{
  CAMLparam2(vi, name);
  CAMLlocal1(v);
  inst_t *i = Inst_val(vi);
  wasmtime_extern_t item;
  if (!INST_OK(i)) { set_error("global: ", "instance freed", 14); CAMLreturn(result_error_msg()); }
  if (!wasmtime_instance_export_get(i->ctx, &i->inst, String_val(name), caml_string_length(name), &item)) {
    set_error("global: no export ", String_val(name), caml_string_length(name));
    CAMLreturn(result_error_msg());
  }
  if (item.kind != WASMTIME_EXTERN_GLOBAL) {
    wasmtime_extern_delete(&item);
    set_error("global: not a global: ", String_val(name), caml_string_length(name));
    CAMLreturn(result_error_msg());
  }
  wasm_globaltype_t *ty = wasmtime_global_type(i->ctx, &item.of.global);
  int ok = wasm_valtype_kind(wasm_globaltype_content(ty)) == WASM_I32 && wasm_globaltype_mutability(ty) == WASM_VAR;
  wasm_globaltype_delete(ty);
  if (!ok) {
    set_error("global: not a mutable i32: ", String_val(name), caml_string_length(name));
    CAMLreturn(result_error_msg());
  }
  v = caml_alloc_custom(&glob_ops, sizeof(glob_t), 0, 1);
  Glob_val(v)->g = item.of.global;
  CAMLreturn(block1(0, v));
}

/* instance -> global -> int: its value as an unsigned 32-bit value (-1
   when the instance was freed). No allocation. */
CAMLprim value ol_wasm_global_get(value vi, value vg)
{
  inst_t *i = Inst_val(vi);
  wasmtime_val_t v;
  if (!INST_OK(i)) return Val_long(-1);
  wasmtime_global_get(i->ctx, &Glob_val(vg)->g, &v);
  return Val_long((intnat) (uint32_t) v.of.i32);
}

/* instance -> global -> int -> bool: sets it to the int's low 32 bits;
   false if that failed. No allocation. */
CAMLprim value ol_wasm_global_set(value vi, value vg, value vx)
{
  inst_t *i = Inst_val(vi);
  wasmtime_val_t v;
  if (!INST_OK(i)) return Val_false;
  v.kind = WASMTIME_I32;
  v.of.i32 = (int32_t) Long_val(vx);
  wasmtime_error_t *err = wasmtime_global_set(i->ctx, &Glob_val(vg)->g, &v);
  if (err != NULL) { take_error("global_set: ", err); return Val_false; }
  return Val_true;
}

/* ---- memory ---- */

/* the instance's memory and its size in bytes (NULL and 0 without one) */
static uint8_t *mem_data(inst_t *i, size_t *size)
{
  if (!INST_OK(i) || !i->has_mem) { *size = 0; return NULL; }
  *size = wasmtime_memory_data_size(i->ctx, &i->mem);
  return wasmtime_memory_data(i->ctx, &i->mem);
}

/* instance -> int -> unit: each later call traps after about that many
   milliseconds (<= 0: no limit) */
CAMLprim value ol_wasm_set_timeout(value vi, value vms)
{
  inst_t *i = Inst_val(vi);
  i->deadline = deadline_of_ms(Long_val(vms));
  i->last_epoch = 0;
  return Val_unit;
}

/* Fused carried-step fast path ([@@noalloc]):
   sets hp = new_hp, refreshes epoch if needed, calls step(arg), reads ctop
   into out[0] and whether view still matches memory into out[1].
   Returns unsigned 32-bit result of step(arg), or -1 on trap/error. */
CAMLprim value ol_wasm_step_fast(value vi, value vhp, value vctop, value vf, value vv, value vout, value vnew_hp, value varg)
{
  inst_t *i = Inst_val(vi);
  fn_t *f = Fn_val(vf);
  if (!INST_OK(i) || f->np != 1 || f->pk[0] != 'i' || f->nr != 1 || f->rk != 'i' || Wosize_val(vout) < 2) {
    set_error("step_fast: ", "bad arguments", 13);
    return Val_long(-1);
  }
  wasmtime_val_t gv;
  gv.kind = WASMTIME_I32;
  gv.of.i32 = (int32_t) Long_val(vnew_hp);
  wasmtime_error_t *err = wasmtime_global_set(i->ctx, &Glob_val(vhp)->g, &gv);
  if (err != NULL) { take_error("step_fast hp: ", err); return Val_long(-1); }
  wasmtime_val_raw_t raw[1];
  raw[0].i64 = 0;
  raw[0].i32 = (int32_t) Long_val(varg);
  wasm_trap_t *trap = NULL;
  refresh_epoch(i);
  err = wasmtime_func_call_unchecked(i->ctx, &f->f, raw, 1, &trap);
  if (err != NULL) { take_error("call: ", err); return Val_long(-1); }
  if (trap != NULL) { take_trap("trap: ", trap); return Val_long(-1); }
  wasmtime_global_get(i->ctx, &Glob_val(vctop)->g, &gv);
  Field(vout, 0) = Val_long((intnat) (uint32_t) gv.of.i32);
  size_t n;
  uint8_t *d = mem_data(i, &n);
  int ok = d != NULL && (void *) d == Caml_ba_data_val(vv) && (intnat) n == Caml_ba_array_val(vv)->dim[0];
  Field(vout, 1) = Val_bool(ok);
  return Val_long((intnat) (uint32_t) raw[0].i32);
}

CAMLprim value ol_wasm_step_fast_byte(value *argv, int argn)
{
  (void) argn;
  return ol_wasm_step_fast(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6], argv[7]);
}

/* instance -> char bigarray: the memory itself, not a copy (empty without
   one). Valid only until the next call into the instance or its
   finalization (a memory.grow may move it): wasmrt.mli says so, and its
   users read it at once. */
CAMLprim value ol_wasm_mem_view(value vi)
{
  CAMLparam1(vi);
  CAMLlocal1(ba);
  size_t n;
  uint8_t *d = mem_data(Inst_val(vi), &n);
  if (d == NULL) n = 0;
  ba = caml_ba_alloc_dims(CAML_BA_CHAR | CAML_BA_C_LAYOUT | CAML_BA_EXTERNAL, 1, d, (intnat) n);
  CAMLreturn(ba);
}

/* instance -> view -> bool: the view is still the memory (same address,
   same size): no memory.grow since it was taken. No allocation. */
CAMLprim value ol_wasm_view_ok(value vi, value vv)
{
  size_t n;
  uint8_t *d = mem_data(Inst_val(vi), &n);
  return Val_bool(d != NULL && (void *) d == Caml_ba_data_val(vv) && (intnat) n == Caml_ba_array_val(vv)->dim[0]);
}

/* instance -> top -> bool: the memory holds at least [top] bytes, grown
   (whole pages, as the module's alloc grows it) when it was smaller; false
   when top is 2^32 or more, or the memory cannot grow that far (its limit,
   OL_WASM_MAX_MEMORY). No allocation. */
CAMLprim value ol_wasm_mem_reserve(value vi, value vtop)
{
  inst_t *i = Inst_val(vi);
  intnat top = Long_val(vtop);
  size_t n;
  if (mem_data(i, &n) == NULL || top < 0 || top > (intnat) 0xffffffff) return Val_false;
  if ((size_t) top <= n) return Val_true;
  uint64_t pages = ((uint64_t) top - n + 65535) / 65536, prev;
  wasmtime_error_t *err = wasmtime_memory_grow(i->ctx, &i->mem, pages, &prev);
  if (err != NULL) { take_error("mem_reserve: ", err); return Val_false; }
  return Val_true;
}

/* instance -> pos -> count -> stride -> offsets -> int: the sum of the
   little-endian u32 words at pos + r * stride + o, for r below count and o
   in offsets; -1 if any of them lies outside memory. Reads in place (the
   in-module reclaim's room: every string length of a table's rows). */
CAMLprim value ol_wasm_mem_sum32(value vi, value vp, value vc, value vs, value vo)
{
  size_t n;
  const uint8_t *d = mem_data(Inst_val(vi), &n);
  intnat p = Long_val(vp), c = Long_val(vc), s = Long_val(vs);
  mlsize_t k = Wosize_val(vo), j;
  if (d == NULL || p < 0 || c < 0 || s < 0) return Val_long(-1);
  if (c == 0 || k == 0) return Val_long(0);
  if ((uint64_t) p > (uint64_t) n) return Val_long(-1);
  uint64_t rem = (uint64_t) n - (uint64_t) p;
  if (s > 0 && (uint64_t) (c - 1) > rem / (uint64_t) s) return Val_long(-1);
  uint64_t last = (uint64_t) p + (uint64_t) (c - 1) * (uint64_t) s;
  uint64_t tail = (uint64_t) n - last;
  for (j = 0; j < k; j++) {
    intnat o = Long_val(Field(vo, j));
    if (o < 0 || (uint64_t) o > tail || tail - (uint64_t) o < 4)
      return Val_long(-1);
  }
  uint64_t sum = 0;
  for (intnat r = 0; r < c; r++) {
    const uint8_t *row = d + p + (size_t) r * (size_t) s;
    for (j = 0; j < k; j++) {
      const uint8_t *w = row + Long_val(Field(vo, j));
      sum += (uint64_t) w[0] | ((uint64_t) w[1] << 8) | ((uint64_t) w[2] << 16) | ((uint64_t) w[3] << 24);
    }
  }
  if (sum > (uint64_t) Max_long) return Val_long(-1);
  return Val_long((intnat) sum);
}

/* instance -> int: the memory's size in bytes (0 without one) */
CAMLprim value ol_wasm_mem_size(value vi)
{
  size_t n;
  mem_data(Inst_val(vi), &n);
  return Val_long(n);
}

/* instance -> int -> int: the byte at an address, or -1 outside memory */
CAMLprim value ol_wasm_mem_get(value vi, value va)
{
  size_t n;
  uint8_t *d = mem_data(Inst_val(vi), &n);
  intnat a = Long_val(va);
  if (d == NULL || a < 0 || (uintnat) a >= n) return Val_long(-1);
  return Val_long(d[a]);
}

/* instance -> pos -> len -> string option: a copy of [pos, pos+len), None if
   any of it is outside memory */
CAMLprim value ol_wasm_mem_read(value vi, value vp, value vl)
{
  CAMLparam3(vi, vp, vl);
  CAMLlocal1(s);
  size_t n;
  uint8_t *d = mem_data(Inst_val(vi), &n);
  intnat p = Long_val(vp), l = Long_val(vl);
  if (d == NULL || p < 0 || l < 0 || (uintnat) p > n || (uintnat) l > n - (uintnat) p) CAMLreturn(Val_none);
  s = caml_alloc_string(l);
  d = mem_data(Inst_val(vi), &n); /* the OCaml allocation does not move it; read again anyway */
  memcpy(Bytes_val(s), d + p, l);
  CAMLreturn(block1(0, s));
}

/* instance -> pos -> string -> bool: writes the bytes at pos; false (and
   nothing written) if any of them would fall outside memory */
CAMLprim value ol_wasm_mem_write(value vi, value vp, value s)
{
  size_t n;
  uint8_t *d = mem_data(Inst_val(vi), &n);
  intnat p = Long_val(vp);
  size_t l = caml_string_length(s);
  if (d == NULL || p < 0 || (uintnat) p > n || l > n - (uintnat) p) return Val_false;
  memcpy(d + p, String_val(s), l);
  return Val_true;
}

#else /* no wasmtime: every entry point says so */

static value unavailable_error(void)
{
  static const char m[] = "wasmtime unavailable (built without WASMTIME_DIR; use the ol-dev:wasmrt image)";
  set_error("", m, sizeof(m) - 1);
  return result_error_msg();
}

CAMLprim value ol_wasm_available(value unit) { return Val_false; }
CAMLprim value ol_wasm_version(value unit) { return caml_copy_string("none"); }
CAMLprim value ol_wasm_module_new(value b) { return unavailable_error(); }
CAMLprim value ol_wasm_module_serialize(value m) { return Val_none; }
CAMLprim value ol_wasm_module_deserialize(value b, value o) { return unavailable_error(); }
CAMLprim value ol_wasm_instantiate(value m, value x, value t) { return unavailable_error(); }
CAMLprim value ol_wasm_instance_free(value i) { (void)i; return Val_unit; }
CAMLprim value ol_wasm_set_timeout(value i, value t) { return Val_unit; }
CAMLprim value ol_wasm_mem_view(value i)
{
  return caml_ba_alloc_dims(CAML_BA_CHAR | CAML_BA_C_LAYOUT, 1, NULL, 0);
}
CAMLprim value ol_wasm_func(value i, value n, value s) { return unavailable_error(); }
CAMLprim value ol_wasm_call(value i, value f, value a) { return Val_none; }
CAMLprim value ol_wasm_mem_size(value i) { return Val_long(0); }
CAMLprim value ol_wasm_mem_get(value i, value a) { return Val_long(-1); }
CAMLprim value ol_wasm_mem_read(value i, value p, value l) { return Val_none; }
CAMLprim value ol_wasm_mem_write(value i, value p, value s) { return Val_false; }
CAMLprim value ol_wasm_call1_i32(value i, value f, value a) { return Val_long(-1); }
CAMLprim value ol_wasm_global(value i, value n) { return unavailable_error(); }
CAMLprim value ol_wasm_global_get(value i, value g) { return Val_long(-1); }
CAMLprim value ol_wasm_global_set(value i, value g, value x) { return Val_false; }
CAMLprim value ol_wasm_view_ok(value i, value v) { return Val_false; }
CAMLprim value ol_wasm_mem_reserve(value i, value t) { return Val_false; }
CAMLprim value ol_wasm_mem_sum32(value i, value p, value c, value s, value o) { return Val_long(-1); }
CAMLprim value ol_wasm_step_fast(value i, value hp, value ctop, value f, value v, value out, value nhp, value a) {
  (void)i; (void)hp; (void)ctop; (void)f; (void)v; (void)out; (void)nhp; (void)a;
  return Val_long(-1);
}
CAMLprim value ol_wasm_step_fast_byte(value *argv, int argn) { (void)argv; (void)argn; return Val_long(-1); }

#endif
