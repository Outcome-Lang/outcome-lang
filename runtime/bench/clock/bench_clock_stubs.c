/* A high-resolution monotonic clock for the benchmarks. Unix.gettimeofday
   advances in steps of up to several milliseconds on Windows, longer than a
   whole timed batch. Same clocks as Rust's std::time::Instant. */
#include <caml/mlvalues.h>
#include <caml/alloc.h>
#ifdef _WIN32
#include <windows.h>
CAMLprim value ol_bench_now(value unit) {
  static LARGE_INTEGER f;
  LARGE_INTEGER c;
  (void) unit;
  if (f.QuadPart == 0) QueryPerformanceFrequency(&f);
  QueryPerformanceCounter(&c);
  return caml_copy_double((double) c.QuadPart / (double) f.QuadPart);
}
#else
#include <time.h>
CAMLprim value ol_bench_now(value unit) {
  struct timespec t;
  (void) unit;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return caml_copy_double((double) t.tv_sec + (double) t.tv_nsec * 1e-9);
}
#endif
