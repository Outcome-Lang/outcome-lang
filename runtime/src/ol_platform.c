/* Cross-platform OS primitives for Outcome Lang:
   - Cryptographically secure random bytes (getrandom / arc4random_buf / SystemFunction036)
   - Monotonic boot-relative uptime including suspend (CLOCK_BOOTTIME / mach_continuous_time / GetTickCount64)
   - Boot session identifier (Linux /proc/sys/kernel/random/boot_id, macOS kern.bootsessionuuid)
   - Dual-stack IPV6_V6ONLY socket option
   - A listening port no other process can take over
   - Pipes whose writes do not wait
   - How many descriptors the process may have
   - Process shutdown flag (Unix SIGINT/SIGTERM, Windows SetConsoleCtrlHandler) */

#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#else
#include <fcntl.h>
#include <signal.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/random.h>
#endif
#ifdef __APPLE__
#include <mach/mach_time.h>
#include <sys/sysctl.h>
#endif
#endif

#include <caml/alloc.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <caml/unixsupport.h>

static volatile sig_atomic_t ol_shutdown_flag = 0;

#ifdef _WIN32
static BOOL WINAPI ol_console_ctrl_handler(DWORD ctrl_type)
{
  switch (ctrl_type) {
  case CTRL_C_EVENT:
  case CTRL_BREAK_EVENT:
  case CTRL_CLOSE_EVENT:
  case CTRL_SHUTDOWN_EVENT:
    ol_shutdown_flag = 1;
    return TRUE;
  default:
    return FALSE;
  }
}
#endif

value ol_install_ctrl_handler(value unit)
{
  (void)unit;
#ifdef _WIN32
  SetConsoleCtrlHandler(ol_console_ctrl_handler, TRUE);
#endif
  return Val_unit;
}

value ol_shutdown_requested(value unit)
{
  (void)unit;
  return Val_bool(ol_shutdown_flag != 0);
}

value ol_request_shutdown(value unit)
{
  (void)unit;
  ol_shutdown_flag = 1;
  return Val_unit;
}

value ol_reset_shutdown(value unit)
{
  (void)unit;
  ol_shutdown_flag = 0;
  return Val_unit;
}

/* Before a listening socket is bound: its port is this process's alone.
   Elsewhere SO_REUSEADDR only skips the wait after a restart; on Windows it
   lets any other program that sets it bind the same port as well, and receive
   what clients send here. SO_EXCLUSIVEADDRUSE refuses that. */
value ol_own_port(value fd)
{
#ifdef _WIN32
  BOOL on = TRUE;
  if (setsockopt(Socket_val(fd), SOL_SOCKET, SO_EXCLUSIVEADDRUSE, (const char *)&on, sizeof(on)) != 0) {
    caml_win32_maperr(WSAGetLastError());
    caml_uerror("setsockopt", Nothing);
  }
#else
  int on = 1;
  if (setsockopt(Int_val(fd), SOL_SOCKET, SO_REUSEADDR, &on, sizeof(on)) != 0)
    caml_uerror("setsockopt", Nothing);
#endif
  return Val_unit;
}

/* ulimit -n; the largest int where there is none */
value ol_fd_limit(value unit)
{
  (void)unit;
#ifndef _WIN32
  struct rlimit r;
  if (getrlimit(RLIMIT_NOFILE, &r) == 0 && r.rlim_cur != RLIM_INFINITY && r.rlim_cur < (rlim_t)Max_long)
    return Val_long((intnat)r.rlim_cur);
#endif
  return Val_long(Max_long);
}

value ol_random_bytes(value v_len)
{
  CAMLparam1(v_len);
  CAMLlocal1(res);
  intnat n = Long_val(v_len);
  if (n < 0 || n > (1 << 20)) caml_invalid_argument("ol_random_bytes: invalid length");
  res = caml_alloc_string((mlsize_t)n);
  unsigned char *buf = (unsigned char *)Bytes_val(res);
  if (n == 0) CAMLreturn(res);

#ifdef _WIN32
  typedef BOOLEAN (WINAPI *rtl_gen_random_fn)(PVOID, ULONG);
  static rtl_gen_random_fn fn = NULL;
  if (fn == NULL) {
    HMODULE adv = GetModuleHandleA("advapi32.dll");
    if (adv == NULL) adv = LoadLibraryA("advapi32.dll");
    if (adv != NULL) {
      fn = (rtl_gen_random_fn)(void *)GetProcAddress(adv, "SystemFunction036");
    }
  }
  if (fn == NULL || !fn(buf, (ULONG)n)) {
    caml_failwith("ol_random_bytes: OS CSPRNG failed");
  }
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
  arc4random_buf(buf, (size_t)n);
#else
  size_t got = 0;
#ifdef __linux__
  while (got < (size_t)n) {
    ssize_t r = getrandom(buf + got, (size_t)n - got, 0);
    if (r < 0) {
      if (errno == EINTR) continue;
      if (errno == ENOSYS) break;
      caml_failwith("ol_random_bytes: getrandom failed");
    }
    got += (size_t)r;
  }
#endif
  if (got < (size_t)n) {
    int fd = open("/dev/urandom", O_RDONLY);
    if (fd < 0) caml_failwith("ol_random_bytes: cannot open /dev/urandom");
    while (got < (size_t)n) {
      ssize_t r = read(fd, buf + got, (size_t)n - got);
      if (r < 0) {
        if (errno == EINTR) continue;
        close(fd);
        caml_failwith("ol_random_bytes: read /dev/urandom failed");
      }
      if (r == 0) {
        close(fd);
        caml_failwith("ol_random_bytes: unexpected EOF on /dev/urandom");
      }
      got += (size_t)r;
    }
    close(fd);
  }
#endif
  CAMLreturn(res);
}

value ol_boot_uptime(value unit)
{
  CAMLparam1(unit);
  CAMLlocal2(some, flt);
  double secs = -1.0;

#ifdef _WIN32
  secs = (double)GetTickCount64() / 1000.0;
#elif defined(__linux__)
  struct timespec ts;
#ifdef CLOCK_BOOTTIME
  if (clock_gettime(CLOCK_BOOTTIME, &ts) == 0) {
    secs = (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
  }
#endif
  if (secs < 0.0) {
    FILE *f = fopen("/proc/uptime", "r");
    if (f != NULL) {
      if (fscanf(f, "%lf", &secs) != 1) secs = -1.0;
      fclose(f);
    }
  }
#elif defined(__APPLE__)
  mach_timebase_info_data_t tb;
  if (mach_timebase_info(&tb) == KERN_SUCCESS && tb.denom != 0) {
    uint64_t t = mach_continuous_time();
    secs = ((double)t * (double)tb.numer / (double)tb.denom) * 1e-9;
  }
#else
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0) {
    secs = (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
  }
#endif

  if (secs < 0.0) CAMLreturn(Val_none);
  flt = caml_copy_double(secs);
  some = caml_alloc(1, 0);
  Store_field(some, 0, flt);
  CAMLreturn(some);
}

value ol_boot_id(value unit)
{
  CAMLparam1(unit);
  CAMLlocal2(some, str);
  char buf[128];
  buf[0] = '\0';

#ifdef __linux__
  FILE *f = fopen("/proc/sys/kernel/random/boot_id", "r");
  if (f != NULL) {
    if (fgets(buf, sizeof(buf), f) != NULL) {
      size_t len = strlen(buf);
      while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r' || buf[len - 1] == ' ')) {
        buf[--len] = '\0';
      }
    }
    fclose(f);
  }
#elif defined(__APPLE__)
  size_t len = sizeof(buf) - 1;
  if (sysctlbyname("kern.bootsessionuuid", buf, &len, NULL, 0) == 0) {
    buf[len] = '\0';
    while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r' || buf[len - 1] == '\0')) {
      buf[--len] = '\0';
    }
  } else {
    buf[0] = '\0';
  }
#else
  (void)buf;
#endif

  if (buf[0] == '\0') CAMLreturn(Val_none);
  str = caml_copy_string(buf);
  some = caml_alloc(1, 0);
  Store_field(some, 0, str);
  CAMLreturn(some);
}

value ol_set_ipv6_v6only(value v_fd, value v_only)
{
  int flag = Bool_val(v_only) ? 1 : 0;
#ifdef _WIN32
  if (Descr_kind_val(v_fd) == KIND_SOCKET) {
    SOCKET s = Socket_val(v_fd);
    (void)setsockopt(s, IPPROTO_IPV6, IPV6_V6ONLY, (const char *)&flag, sizeof(flag));
  }
#else
  int fd = Int_val(v_fd);
  (void)setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &flag, sizeof(flag));
#endif
  return Val_unit;
}

value ol_set_nonblock_pipe(value v_fd)
{
#ifdef _WIN32
  DWORD mode = PIPE_NOWAIT;
  if (!SetNamedPipeHandleState(Handle_val(v_fd), &mode, NULL, NULL)) {
    win32_maperr(GetLastError());
    uerror("SetNamedPipeHandleState", Nothing);
  }
#else
  int fd = Int_val(v_fd);
  int flags = fcntl(fd, F_GETFL, 0);
  if (flags < 0 || fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0) uerror("fcntl", Nothing);
#endif
  return Val_unit;
}
