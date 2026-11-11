/* a high-resolution clock for tbench (Unix.gettimeofday is coarse on Windows) */
#include <caml/mlvalues.h>
#include <caml/alloc.h>
#ifdef _WIN32
#include <windows.h>
#define PSAPI_VERSION 2
#include <psapi.h>
value tbench_cpu(value unit) {
  FILETIME created, exited, kernel, user;
  ULARGE_INTEGER k, u;
  if (!GetProcessTimes(GetCurrentProcess(), &created, &exited, &kernel, &user)) return caml_copy_double(-1.);
  k.LowPart = kernel.dwLowDateTime; k.HighPart = kernel.dwHighDateTime;
  u.LowPart = user.dwLowDateTime; u.HighPart = user.dwHighDateTime;
  return caml_copy_double(((double)k.QuadPart + (double)u.QuadPart) * 1e-7);
}
value tbench_peak_rss(value unit) {
  PROCESS_MEMORY_COUNTERS counters;
  if (!GetProcessMemoryInfo(GetCurrentProcess(), &counters, sizeof(counters))) return caml_copy_double(-1.);
  return caml_copy_double((double)counters.PeakWorkingSetSize);
}
value tbench_now(value unit) {
  static LARGE_INTEGER f; LARGE_INTEGER c;
  if (f.QuadPart == 0) QueryPerformanceFrequency(&f);
  QueryPerformanceCounter(&c);
  return caml_copy_double((double)c.QuadPart / (double)f.QuadPart);
}
#else
#include <time.h>
#include <sys/resource.h>
value tbench_cpu(value unit) {
  struct rusage r; getrusage(RUSAGE_SELF, &r);
  return caml_copy_double((double)r.ru_utime.tv_sec + r.ru_utime.tv_usec * 1e-6 +
    (double)r.ru_stime.tv_sec + r.ru_stime.tv_usec * 1e-6);
}
value tbench_peak_rss(value unit) {
  struct rusage r; getrusage(RUSAGE_SELF, &r);
#ifdef __APPLE__
  return caml_copy_double((double)r.ru_maxrss);
#else
  return caml_copy_double((double)r.ru_maxrss * 1024.);
#endif
}
value tbench_now(value unit) {
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
  return caml_copy_double((double)t.tv_sec + (double)t.tv_nsec * 1e-9);
}
#endif
