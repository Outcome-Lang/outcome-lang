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
#include <limits.h>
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
  intnat raw_n = Long_val(max);
  int n = raw_n < 1 ? 1 : (raw_n > 65536 ? 65536 : (int) raw_n);
  intnat raw_t = Long_val(timeout);
  int t = raw_t < 0 ? -1 : (raw_t > INT_MAX ? INT_MAX : (int) raw_t);
  struct epoll_event stack_evs[256];
  struct epoll_event *evs = n <= 256 ? stack_evs : malloc(sizeof(struct epoll_event) * (size_t) n);
  if (evs == NULL) caml_raise_out_of_memory();
  int e = Int_val(ep);
  caml_enter_blocking_section();
  int r = epoll_wait(e, evs, n, t);
  int err = errno;
  caml_leave_blocking_section();
  if (r < 0) {
    if (evs != stack_evs) free(evs);
    if (err == EINTR) CAMLreturn(caml_alloc(0, 0));
    unix_error(err, "epoll_wait", Nothing);
  }
  int *fds_flags = NULL;
  if (evs != stack_evs && r > 0) {
    /* Copy ready results to a small buffer or handle via stack before OCaml alloc
       would leak evs on Out_of_memory; for n <= 256 evs is stack-allocated. */
    fds_flags = malloc(sizeof(int) * 2 * (size_t) r);
    if (fds_flags != NULL) {
      for (int i = 0; i < r; i++) {
        unsigned int x = evs[i].events;
        int f = 0;
        if (x & (EPOLLIN | EPOLLRDHUP | EPOLLHUP | EPOLLERR)) f |= 1;
        if (x & (EPOLLOUT | EPOLLHUP | EPOLLERR)) f |= 2;
        fds_flags[2 * i] = evs[i].data.fd;
        fds_flags[2 * i + 1] = f;
      }
      free(evs);
      evs = NULL;
    }
  }
  res = caml_alloc(2 * r, 0);
  if (fds_flags != NULL) {
    for (int i = 0; i < r; i++) {
      Store_field(res, 2 * i, Val_int(fds_flags[2 * i]));
      Store_field(res, 2 * i + 1, Val_int(fds_flags[2 * i + 1]));
    }
    free(fds_flags);
  } else {
    for (int i = 0; i < r; i++) {
      unsigned int x = evs[i].events;
      int f = 0;
      if (x & (EPOLLIN | EPOLLRDHUP | EPOLLHUP | EPOLLERR)) f |= 1;
      if (x & (EPOLLOUT | EPOLLHUP | EPOLLERR)) f |= 2;
      Store_field(res, 2 * i, Val_int(evs[i].data.fd));
      Store_field(res, 2 * i + 1, Val_int(f));
    }
    if (evs != stack_evs) free(evs);
  }
  CAMLreturn(res);
}

#else

value ol_ioset_create(value unit) { (void)unit; caml_failwith("the server needs Linux (epoll)"); }
value ol_ioset_set(value ep, value fd, value want) { (void)ep; (void)fd; (void)want; return Val_unit; }
value ol_ioset_wait(value ep, value max, value timeout) { (void)ep; (void)max; (void)timeout; return caml_alloc(0, 0); }

#endif
