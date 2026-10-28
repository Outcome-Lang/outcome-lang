#include <caml/mlvalues.h>
#include <caml/memory.h>
#include <caml/alloc.h>
#include <caml/fail.h>
#ifdef _WIN32
#include <windows.h>
#else
#include <time.h>
#endif

CAMLprim value ol_gir_clock(value unit) {
  CAMLparam1(unit);
  double seconds;
#ifdef _WIN32
  LARGE_INTEGER counter, frequency;
  if (!QueryPerformanceCounter(&counter) || !QueryPerformanceFrequency(&frequency))
    caml_failwith("monotonic performance clock unavailable");
  seconds = (double)counter.QuadPart / (double)frequency.QuadPart;
#else
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0)
    caml_failwith("monotonic performance clock unavailable");
  seconds = (double)ts.tv_sec + (double)ts.tv_nsec / 1000000000.0;
#endif
  CAMLreturn(caml_copy_double(seconds));
}
