/* a high-resolution clock for tbench (Unix.gettimeofday is coarse on Windows) */
#include <caml/mlvalues.h>
#include <caml/alloc.h>
#ifdef _WIN32
#include <windows.h>
value tbench_now(value unit) {
  static LARGE_INTEGER f; LARGE_INTEGER c;
  if (f.QuadPart == 0) QueryPerformanceFrequency(&f);
  QueryPerformanceCounter(&c);
  return caml_copy_double((double)c.QuadPart / (double)f.QuadPart);
}
#else
#include <time.h>
value tbench_now(value unit) {
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
  return caml_copy_double((double)t.tv_sec + (double)t.tv_nsec * 1e-9);
}
#endif
