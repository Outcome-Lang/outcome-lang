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
   are short). */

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

#ifdef HAVE_WASMTIME

#include <wasmtime.h>

#ifdef _WIN32
#include <windows.h>
#else
#include <pthread.h>
#include <time.h>
#endif

/* The process's engine, made once (pthread_once: domains may race), with
   epoch interruption on: a detached thread advances the engine's epoch
   every EPOCH_MS milliseconds, and every call sets its deadline that many
   epochs ahead (ol_wasm_call), so a call running past its time limit traps
   (a bail) instead of hanging the tick. */
#define EPOCH_MS 10
static wasm_engine_t *engine = NULL;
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

static void make_engine(void)
{
  wasm_config_t *cfg = wasm_config_new();
  /* Compile one function at a time. Admission builders have bounded memory;
     parallel Cranelift workers multiply their temporary working sets even
     when the container has only one CPU. Generated code is unchanged. */
  wasmtime_config_parallel_compilation_set(cfg, false);
  wasmtime_config_cranelift_opt_level_set(cfg, WASMTIME_OPT_LEVEL_SPEED);
  wasmtime_config_epoch_interruption_set(cfg, true);
  engine = wasm_engine_new_with_config(cfg); /* takes cfg */
#ifdef _WIN32
  HANDLE ticker = CreateThread(NULL, 0, epoch_ticker, NULL, 0, NULL);
  if (ticker) CloseHandle(ticker);
  else { wasm_engine_delete(engine); engine = NULL; }
#else
  pthread_t t;
  pthread_attr_t a;
  pthread_attr_init(&a);
  pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
  int rc = pthread_create(&t, &a, epoch_ticker, NULL);
  pthread_attr_destroy(&a);
  if (rc != 0) { wasm_engine_delete(engine); engine = NULL; }
#endif
}

#ifdef _WIN32
static BOOL CALLBACK make_engine_once(PINIT_ONCE once, PVOID parameter, PVOID *context)
{
  (void)once; (void)parameter; (void)context;
  make_engine();
  return engine != NULL;
}
#endif

static wasm_engine_t *get_engine(void)
{
#ifdef _WIN32
  if (!InitOnceExecuteOnce(&engine_once, make_engine_once, NULL, NULL))
    caml_failwith("wasmtime: cannot start epoch timer");
#else
  pthread_once(&engine_once, make_engine);
  if (engine == NULL)
    caml_failwith("wasmtime: cannot start epoch timer");
#endif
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
  wasmtime_error_t *err =
    wasmtime_module_new(get_engine(), (const uint8_t *) String_val(bytes), caml_string_length(bytes), &mod);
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
   result. wasmtime checks the artifact was made by this version with a
   compatible configuration; it does not check the code itself, so the
   cache's files are trusted (wasmrt.ml keys them by a digest of the Wasm
   bytes and only reads what it wrote, see there). */
CAMLprim value ol_wasm_module_deserialize(value bytes)
{
  CAMLparam1(bytes);
  CAMLlocal1(m);
  wasmtime_module_t *mod = NULL;
  wasmtime_error_t *err =
    wasmtime_module_deserialize(get_engine(), (const uint8_t *) String_val(bytes), caml_string_length(bytes), &mod);
  if (err != NULL) { take_error("deserialize: ", err); CAMLreturn(result_error_msg()); }
  m = alloc_module(mod);
  CAMLreturn(block1(0, m));
}

/* Load the trusted native cache directly, avoiding an OCaml string and a
   second copy of the compiled code. Wasmtime can map the file itself. */
CAMLprim value ol_wasm_module_deserialize_file(value path)
{
  CAMLparam1(path);
  CAMLlocal1(m);
  wasmtime_module_t *mod = NULL;
  wasmtime_error_t *err = wasmtime_module_deserialize_file(get_engine(), String_val(path), &mod);
  if (err != NULL) { take_error("deserialize_file: ", err); CAMLreturn(result_error_msg()); }
  m = alloc_module(mod);
  CAMLreturn(block1(0, m));
}

/* ---- instances ---- */

typedef struct {
  wasmtime_store_t *store;
  wasmtime_context_t *ctx;
  wasmtime_instance_t inst;
  wasmtime_memory_t mem;
  int has_mem;
  uint64_t deadline;   /* epochs each call may run (EPOCH_MS each) */
  uint64_t last_epoch; /* g_epoch when deadline was last refreshed */
} inst_t;

static inline void refresh_epoch(inst_t *i)
{
  uint64_t ep = load_epoch();
  if (i->deadline <= 2 || i->last_epoch != ep) {
    wasmtime_context_set_epoch_deadline(i->ctx, i->deadline);
    i->last_epoch = ep;
  }
}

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
   "memory" if it has one. The store's linear memory may grow to at most
   max_memory bytes (<= 0: unlimited; memory.grow past it returns -1), and
   each call (and the start function) traps after about timeout_ms
   milliseconds (<= 0: no limit). */
CAMLprim value ol_wasm_instantiate(value m, value vmax, value vms)
{
  CAMLparam3(m, vmax, vms);
  CAMLlocal1(v);
  wasmtime_store_t *store = wasmtime_store_new(get_engine(), NULL, NULL);
  wasmtime_context_t *ctx = wasmtime_store_context(store);
  if (Long_val(vmax) > 0) wasmtime_store_limiter(store, (int64_t) Long_val(vmax), -1, -1, -1, -1);
  uint64_t deadline = deadline_of_ms(Long_val(vms));
  wasmtime_context_set_epoch_deadline(ctx, deadline);
  wasmtime_instance_t inst;
  wasm_trap_t *trap = NULL;
  wasmtime_error_t *err = wasmtime_instance_new(ctx, Module_val(m), NULL, 0, &inst, &trap);
  if (err != NULL) { take_error("instantiate: ", err); wasmtime_store_delete(store); CAMLreturn(result_error_msg()); }
  if (trap != NULL) { take_trap("instantiate (start trapped): ", trap); wasmtime_store_delete(store); CAMLreturn(result_error_msg()); }
  /* Report store/linear-memory weight so OCaml GC reclaims evicted instances. */
  v = caml_alloc_custom(&inst_ops, sizeof(inst_t), 2 * 1024 * 1024, 64 * 1024 * 1024);
  inst_t *i = Inst_val(v);
  i->store = store;
  i->ctx = ctx;
  i->inst = inst;
  i->has_mem = 0;
  i->deadline = deadline;
  i->last_epoch = 0;
  wasmtime_extern_t item;
  if (wasmtime_instance_export_get(ctx, &inst, "memory", 6, &item)) {
    if (item.kind == WASMTIME_EXTERN_MEMORY) { i->mem = item.of.memory; i->has_mem = 1; }
    else wasmtime_extern_delete(&item);
  }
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
  if (i->store == NULL) { set_error("func: ", "instance freed", 14); CAMLreturn(result_error_msg()); }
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
  if (i->store == NULL || (int) Wosize_val(args) != f->np) { set_error("call: ", "bad arguments", 13); return Val_none; }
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
  if (i->store == NULL || f->np != 1 || f->pk[0] != 'i' || f->nr != 1 || f->rk != 'i') {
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
  if (i->store == NULL) { set_error("global: ", "instance freed", 14); CAMLreturn(result_error_msg()); }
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
  if (i->store == NULL) return Val_long(-1);
  wasmtime_global_get(i->ctx, &Glob_val(vg)->g, &v);
  return Val_long((intnat) (uint32_t) v.of.i32);
}

/* instance -> global -> int -> bool: sets it to the int's low 32 bits;
   false if that failed. No allocation. */
CAMLprim value ol_wasm_global_set(value vi, value vg, value vx)
{
  inst_t *i = Inst_val(vi);
  wasmtime_val_t v;
  if (i->store == NULL) return Val_false;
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
  if (i->store == NULL || !i->has_mem) { *size = 0; return NULL; }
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
  if (i->store == NULL || f->np != 1 || f->pk[0] != 'i' || f->nr != 1 || f->rk != 'i' || Wosize_val(vout) < 2) {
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
CAMLprim value ol_wasm_module_deserialize(value b) { return unavailable_error(); }
CAMLprim value ol_wasm_module_deserialize_file(value b) { return unavailable_error(); }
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
