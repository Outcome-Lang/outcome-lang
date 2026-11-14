/* Waiting for many descriptors at once, for the server's main loop.

   Unix.select is limited to FD_SETSIZE (1024) descriptors, and select or
   poll cost time in the number of descriptors on every wait. With epoll
   (Linux) a descriptor's interest is registered once, when it changes, and a
   wait costs time in the number of descriptors that are ready.

   ol_ioset_create () is an epoll instance. ol_ioset_set ep fd want sets fd's
   interest: 0 none (removed), 1 readable, 2 writable, 3 both; it works
   whether or not fd is registered yet (MOD, then ADD), and ignores a removal
   of a descriptor that is gone. ol_ioset_wait ep max timeout_ms returns
   [| fd0; flags0; fd1; flags1; ... |] for the ready ones, flags with bit 1
   for readable (or closed, or in error: a read says which) and bit 2 for
   writable. A negative timeout waits indefinitely; EINTR returns nothing.
   The runtime lock is released while waiting, so worker domains keep running
   ticks. */

#include <errno.h>
#include <stdlib.h>
#include <caml/alloc.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <caml/signals.h>
#include <caml/unixsupport.h>

#ifdef __linux__
#include <sys/epoll.h>

value ol_ioset_create(value unit)
{
  (void)unit;
  int ep = epoll_create1(EPOLL_CLOEXEC);
  if (ep < 0) unix_error(errno, "epoll_create1", Nothing);
  return Val_int(ep);
}

value ol_ioset_set(value ep, value fd, value want)
{
  int w = Int_val(want);
  if (w == 0) {
    epoll_ctl(Int_val(ep), EPOLL_CTL_DEL, Int_val(fd), NULL);
    return Val_unit;
  }
  struct epoll_event e;
  e.events = ((w & 1) ? EPOLLIN | EPOLLRDHUP : 0) | ((w & 2) ? EPOLLOUT : 0);
  e.data.fd = Int_val(fd);
  if (epoll_ctl(Int_val(ep), EPOLL_CTL_MOD, Int_val(fd), &e) < 0) {
    if (errno == ENOENT) {
      if (epoll_ctl(Int_val(ep), EPOLL_CTL_ADD, Int_val(fd), &e) < 0 && errno != EEXIST)
        unix_error(errno, "epoll_ctl", Nothing);
    } else if (errno != EBADF)
      unix_error(errno, "epoll_ctl", Nothing);
  }
  return Val_unit;
}

value ol_ioset_wait(value ep, value max, value timeout)
{
  CAMLparam3(ep, max, timeout);
  CAMLlocal1(res);
  int n = Int_val(max);
  if (n < 1) n = 1;
  struct epoll_event *evs = malloc(sizeof(struct epoll_event) * n);
  if (evs == NULL) caml_raise_out_of_memory();
  int e = Int_val(ep), t = Int_val(timeout);
  caml_enter_blocking_section();
  int r = epoll_wait(e, evs, n, t);
  int err = errno;
  caml_leave_blocking_section();
  if (r < 0) {
    free(evs);
    if (err == EINTR) CAMLreturn(caml_alloc(0, 0));
    unix_error(err, "epoll_wait", Nothing);
  }
  res = caml_alloc(2 * r, 0);
  for (int i = 0; i < r; i++) {
    unsigned int x = evs[i].events;
    int f = 0;
    if (x & (EPOLLIN | EPOLLRDHUP | EPOLLHUP | EPOLLERR)) f |= 1;
    if (x & (EPOLLOUT | EPOLLHUP | EPOLLERR)) f |= 2;
    Store_field(res, 2 * i, Val_int(evs[i].data.fd));
    Store_field(res, 2 * i + 1, Val_int(f));
  }
  free(evs);
  CAMLreturn(res);
}

#else

value ol_ioset_create(value unit) { (void)unit; caml_failwith("the server needs Linux (epoll)"); }
value ol_ioset_set(value ep, value fd, value want) { (void)ep; (void)fd; (void)want; return Val_unit; }
value ol_ioset_wait(value ep, value max, value timeout) { (void)ep; (void)max; (void)timeout; return caml_alloc(0, 0); }

#endif

/* ol_os_random n: n bytes from the system's random generator, on Windows
   (elsewhere the server reads /dev/urandom). */
#ifdef _WIN32
#include <windows.h>
#include <string.h>
#include <caml/alloc.h>
/* RtlGenRandom, as advapi32 exports it */
BOOLEAN NTAPI SystemFunction036(PVOID buffer, ULONG length);

value ol_os_random(value n)
{
  CAMLparam1(n);
  CAMLlocal1(res);
  int len = Int_val(n);
  if (len < 0 || len > 4096) caml_invalid_argument("ol_os_random");
  unsigned char buf[4096];
  if (!SystemFunction036(buf, (ULONG)len)) caml_failwith("the system's random generator failed");
  res = caml_alloc_string(len);
  memcpy(Bytes_val(res), buf, len);
  SecureZeroMemory(buf, sizeof buf);
  CAMLreturn(res);
}
#else
value ol_os_random(value n) { (void)n; caml_failwith("ol_os_random is for Windows"); }
#endif
