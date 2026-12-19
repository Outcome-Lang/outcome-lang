/* Waiting for many descriptors at once, for the server's main loop.

   Cross-platform backends:
   - Linux:       epoll (O(ready))
   - macOS / BSD: kqueue / kevent (O(ready))
   - Windows:     WSAPoll for sockets + PeekNamedPipe for pipe handles (token-mapped)
   - Other POSIX: poll(2)

   API:
   - ol_ioset_create () -> opaque handle (custom block or int)
   - ol_ioset_set handle fd token want:
       want = 0 removes; bit 1 = readable; bit 2 = writable.
       On Unix, token == fd (zero lookup overhead); on Windows, token is an
       OCaml-assigned int mapping back to the Unix.file_descr.
   - ol_ioset_wait handle max timeout_ms -> int array [| token0; flags0; ... |]
       flags: bit 1 = readable/closed/error, bit 2 = writable/error.
       Negative timeout waits indefinitely; EINTR returns empty array.
       Releases the OCaml runtime lock while waiting so worker domains keep running. */

#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <windows.h>
#endif

#include <caml/alloc.h>
#include <caml/custom.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <caml/signals.h>
#include <caml/unixsupport.h>

/* =========================================================================
   Linux: epoll
   ========================================================================= */
#if defined(__linux__)
#include <sys/epoll.h>
#include <unistd.h>

value ol_ioset_create(value unit)
{
  (void)unit;
  int ep = epoll_create1(EPOLL_CLOEXEC);
  if (ep < 0) unix_error(errno, "epoll_create1", Nothing);
  return Val_int(ep);
}

value ol_ioset_set(value ep, value fd, value token, value want)
{
  (void)token;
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

/* =========================================================================
   macOS / BSD: kqueue
   ========================================================================= */
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__) || defined(__DragonFly__)
#include <fcntl.h>
#include <sys/event.h>
#include <sys/time.h>
#include <unistd.h>

value ol_ioset_create(value unit)
{
  (void)unit;
  int kq = kqueue();
  if (kq < 0) unix_error(errno, "kqueue", Nothing);
  (void)fcntl(kq, F_SETFD, FD_CLOEXEC);
  return Val_int(kq);
}

value ol_ioset_set(value v_kq, value v_fd, value v_token, value v_want)
{
  (void)v_token;
  int kq = Int_val(v_kq);
  int fd = Int_val(v_fd);
  int w = Int_val(v_want);
  struct kevent ev;
  struct timespec zero = { 0, 0 };

  if (w & 1) {
    EV_SET(&ev, (uintptr_t)fd, EVFILT_READ, EV_ADD | EV_ENABLE, 0, 0, NULL);
    if (kevent(kq, &ev, 1, NULL, 0, &zero) < 0 && errno != EBADF)
      unix_error(errno, "kevent", Nothing);
  } else {
    EV_SET(&ev, (uintptr_t)fd, EVFILT_READ, EV_DELETE, 0, 0, NULL);
    if (kevent(kq, &ev, 1, NULL, 0, &zero) < 0 && errno != ENOENT && errno != EBADF)
      unix_error(errno, "kevent", Nothing);
  }

  if (w & 2) {
    EV_SET(&ev, (uintptr_t)fd, EVFILT_WRITE, EV_ADD | EV_ENABLE, 0, 0, NULL);
    if (kevent(kq, &ev, 1, NULL, 0, &zero) < 0 && errno != EBADF)
      unix_error(errno, "kevent", Nothing);
  } else {
    EV_SET(&ev, (uintptr_t)fd, EVFILT_WRITE, EV_DELETE, 0, 0, NULL);
    if (kevent(kq, &ev, 1, NULL, 0, &zero) < 0 && errno != ENOENT && errno != EBADF)
      unix_error(errno, "kevent", Nothing);
  }
  return Val_unit;
}

value ol_ioset_wait(value v_kq, value v_max, value v_timeout)
{
  CAMLparam3(v_kq, v_max, v_timeout);
  CAMLlocal1(res);
  intnat raw_n = Long_val(v_max);
  int n = raw_n < 1 ? 1 : (raw_n > 65536 ? 65536 : (int)raw_n);
  intnat raw_t = Long_val(v_timeout);
  struct timespec ts;
  struct timespec *tsp = NULL;
  if (raw_t >= 0) {
    ts.tv_sec = (time_t)(raw_t / 1000);
    ts.tv_nsec = (long)((raw_t % 1000) * 1000000L);
    tsp = &ts;
  }
  struct kevent stack_evs[256];
  struct kevent *evs = n <= 256 ? stack_evs : malloc(sizeof(struct kevent) * (size_t)n);
  if (evs == NULL) caml_raise_out_of_memory();
  int kq = Int_val(v_kq);
  caml_enter_blocking_section();
  int r = kevent(kq, NULL, 0, evs, n, tsp);
  int err = errno;
  caml_leave_blocking_section();
  if (r < 0) {
    if (evs != stack_evs) free(evs);
    if (err == EINTR) CAMLreturn(caml_alloc(0, 0));
    unix_error(err, "kevent", Nothing);
  }
  /* Coalesce read + write events for the same fd */
  int stack_out[512];
  int *out = (r <= 256) ? stack_out : malloc(sizeof(int) * 2 * (size_t)r);
  if (out == NULL) {
    if (evs != stack_evs) free(evs);
    caml_raise_out_of_memory();
  }
  int count = 0;
  for (int i = 0; i < r; i++) {
    int fd = (int)evs[i].ident;
    int f = 0;
    if (evs[i].filter == EVFILT_READ) f |= 1;
    if (evs[i].filter == EVFILT_WRITE) f |= 2;
    if (evs[i].flags & (EV_EOF | EV_ERROR)) f |= 1;
    if (evs[i].flags & EV_ERROR) f |= 2;
    int merged = 0;
    for (int j = count - 1; j >= 0 && j >= count - 8; j--) {
      if (out[2 * j] == fd) {
        out[2 * j + 1] |= f;
        merged = 1;
        break;
      }
    }
    if (!merged) {
      out[2 * count] = fd;
      out[2 * count + 1] = f;
      count++;
    }
  }
  if (evs != stack_evs) free(evs);
  res = caml_alloc(2 * count, 0);
  for (int i = 0; i < count; i++) {
    Store_field(res, 2 * i, Val_int(out[2 * i]));
    Store_field(res, 2 * i + 1, Val_int(out[2 * i + 1]));
  }
  if (out != stack_out) free(out);
  CAMLreturn(res);
}

/* =========================================================================
   Windows: WSAPoll (sockets) + PeekNamedPipe (pipe handles)
   ========================================================================= */
#elif defined(_WIN32)

typedef struct {
  int token;
  int is_socket;
  SOCKET sock;
  HANDLE handle;
  int want;
} win_entry;

typedef struct {
  win_entry *items;
  int len;
  int cap;
} win_ioset;

#define Win_ioset_val(v) (*((win_ioset **)Data_custom_val(v)))

static void win_ioset_finalize(value v)
{
  win_ioset *s = Win_ioset_val(v);
  if (s != NULL) {
    free(s->items);
    free(s);
    Win_ioset_val(v) = NULL;
  }
}

static struct custom_operations win_ioset_ops = {
  "ol_win_ioset",
  win_ioset_finalize,
  custom_compare_default,
  custom_hash_default,
  custom_serialize_default,
  custom_deserialize_default,
  custom_compare_ext_default,
  custom_fixed_length_default
};

value ol_ioset_create(value unit)
{
  CAMLparam1(unit);
  CAMLlocal1(v);
  win_ioset *s = (win_ioset *)calloc(1, sizeof(win_ioset));
  if (s == NULL) caml_raise_out_of_memory();
  v = caml_alloc_custom(&win_ioset_ops, sizeof(win_ioset *), 0, 1);
  Win_ioset_val(v) = s;
  CAMLreturn(v);
}

value ol_ioset_set(value v_set, value v_fd, value v_token, value v_want)
{
  win_ioset *s = Win_ioset_val(v_set);
  int tok = Int_val(v_token);
  int w = Int_val(v_want);
  int idx = -1;
  for (int i = 0; i < s->len; i++) {
    if (s->items[i].token == tok) { idx = i; break; }
  }
  if (w == 0) {
    if (idx >= 0) {
      s->items[idx] = s->items[s->len - 1];
      s->len--;
    }
    return Val_unit;
  }
  int is_sock = (Descr_kind_val(v_fd) == KIND_SOCKET) ? 1 : 0;
  SOCKET sock = is_sock ? Socket_val(v_fd) : INVALID_SOCKET;
  HANDLE h = is_sock ? INVALID_HANDLE_VALUE : Handle_val(v_fd);
  if (idx >= 0) {
    s->items[idx].is_socket = is_sock;
    s->items[idx].sock = sock;
    s->items[idx].handle = h;
    s->items[idx].want = w;
    return Val_unit;
  }
  if (s->len == s->cap) {
    int ncap = s->cap == 0 ? 64 : s->cap * 2;
    win_entry *ni = (win_entry *)realloc(s->items, sizeof(win_entry) * (size_t)ncap);
    if (ni == NULL) caml_raise_out_of_memory();
    s->items = ni;
    s->cap = ncap;
  }
  s->items[s->len].token = tok;
  s->items[s->len].is_socket = is_sock;
  s->items[s->len].sock = sock;
  s->items[s->len].handle = h;
  s->items[s->len].want = w;
  s->len++;
  return Val_unit;
}

value ol_ioset_wait(value v_set, value v_max, value v_timeout)
{
  CAMLparam3(v_set, v_max, v_timeout);
  CAMLlocal1(res);
  win_ioset *s = Win_ioset_val(v_set);
  intnat raw_n = Long_val(v_max);
  int max_n = raw_n < 1 ? 1 : (raw_n > 65536 ? 65536 : (int)raw_n);
  intnat raw_t = Long_val(v_timeout);
  int timeout = raw_t < 0 ? -1 : (raw_t > INT_MAX ? INT_MAX : (int)raw_t);

  int total = s->len;
  if (total == 0) {
    int sleep_ms = timeout < 0 ? 50 : (timeout > 50 ? 50 : timeout);
    caml_enter_blocking_section();
    if (sleep_ms > 0) Sleep((DWORD)sleep_ms);
    caml_leave_blocking_section();
    CAMLreturn(caml_alloc(0, 0));
  }

  /* Snapshot entries before releasing the OCaml runtime lock */
  win_entry stack_snap[64];
  win_entry *snap = total <= 64 ? stack_snap : (win_entry *)malloc(sizeof(win_entry) * (size_t)total);
  if (snap == NULL) caml_raise_out_of_memory();
  memcpy(snap, s->items, sizeof(win_entry) * (size_t)total);

  WSAPOLLFD stack_pfds[64];
  int stack_toks[64];
  WSAPOLLFD *pfds = total <= 64 ? stack_pfds : (WSAPOLLFD *)malloc(sizeof(WSAPOLLFD) * (size_t)total);
  int *sock_toks = total <= 64 ? stack_toks : (int *)malloc(sizeof(int) * (size_t)total);
  int *out = (int *)malloc(sizeof(int) * 2 * (size_t)(total < max_n ? total : max_n));
  if (pfds == NULL || sock_toks == NULL || out == NULL) {
    if (snap != stack_snap) free(snap);
    if (pfds != stack_pfds) free(pfds);
    if (sock_toks != stack_toks) free(sock_toks);
    free(out);
    caml_raise_out_of_memory();
  }

  int nsocks = 0;
  int npipes = 0;
  int count = 0;
  int limit = total < max_n ? total : max_n;

  for (int i = 0; i < total; i++) {
    if (snap[i].is_socket) {
      pfds[nsocks].fd = snap[i].sock;
      pfds[nsocks].events = (SHORT)(((snap[i].want & 1) ? POLLRDNORM : 0) | ((snap[i].want & 2) ? POLLWRNORM : 0));
      pfds[nsocks].revents = 0;
      sock_toks[nsocks] = snap[i].token;
      nsocks++;
    } else {
      npipes++;
    }
  }

  caml_enter_blocking_section();
  /* Check pipe handles (used by child ports) without blocking */
  for (int i = 0; i < total && count < limit; i++) {
    if (!snap[i].is_socket) {
      int f = 0;
      if (snap[i].want & 1) {
        DWORD avail = 0;
        if (PeekNamedPipe(snap[i].handle, NULL, 0, NULL, &avail, NULL)) {
          if (avail > 0) f |= 1;
        } else {
          f |= 1; /* EOF / broken pipe: let reader observe it */
        }
      }
      if (snap[i].want & 2) f |= 2;
      if (f != 0) {
        out[2 * count] = snap[i].token;
        out[2 * count + 1] = f;
        count++;
      }
    }
  }

  /* Cap WSAPoll wait to 50ms when waiting indefinitely so Ctrl+C / shutdown is noticed promptly,
     or 10ms when pipe handles are also active */
  int wait_ms = count > 0 ? 0 : timeout;
  if (wait_ms < 0 || wait_ms > 50) wait_ms = (timeout < 0 || timeout > 50) ? 50 : timeout;
  if (npipes > 0 && wait_ms > 10) wait_ms = 10;

  if (nsocks > 0) {
    int r = WSAPoll(pfds, (ULONG)nsocks, wait_ms);
    if (r > 0) {
      for (int i = 0; i < nsocks && count < limit; i++) {
        SHORT re = pfds[i].revents;
        if (re != 0) {
          int f = 0;
          if (re & (POLLRDNORM | POLLRDBAND | POLLHUP | POLLERR | POLLNVAL)) f |= 1;
          if (re & (POLLWRNORM | POLLERR | POLLNVAL)) f |= 2;
          if (f != 0) {
            out[2 * count] = sock_toks[i];
            out[2 * count + 1] = f;
            count++;
          }
        }
      }
    }
  } else if (count == 0 && wait_ms > 0) {
    Sleep((DWORD)wait_ms);
  }
  caml_leave_blocking_section();

  if (snap != stack_snap) free(snap);
  if (pfds != stack_pfds) free(pfds);
  if (sock_toks != stack_toks) free(sock_toks);

  res = caml_alloc(2 * count, 0);
  for (int i = 0; i < count; i++) {
    Store_field(res, 2 * i, Val_int(out[2 * i]));
    Store_field(res, 2 * i + 1, Val_int(out[2 * i + 1]));
  }
  free(out);
  CAMLreturn(res);
}

/* =========================================================================
   Fallback POSIX: poll(2)
   ========================================================================= */
#else
#include <poll.h>

typedef struct {
  struct pollfd *fds;
  int len;
  int cap;
} poll_ioset;

#define Poll_ioset_val(v) (*((poll_ioset **)Data_custom_val(v)))

static void poll_ioset_finalize(value v)
{
  poll_ioset *s = Poll_ioset_val(v);
  if (s != NULL) {
    free(s->fds);
    free(s);
    Poll_ioset_val(v) = NULL;
  }
}

static struct custom_operations poll_ioset_ops = {
  "ol_poll_ioset",
  poll_ioset_finalize,
  custom_compare_default,
  custom_hash_default,
  custom_serialize_default,
  custom_deserialize_default,
  custom_compare_ext_default,
  custom_fixed_length_default
};

value ol_ioset_create(value unit)
{
  CAMLparam1(unit);
  CAMLlocal1(v);
  poll_ioset *s = (poll_ioset *)calloc(1, sizeof(poll_ioset));
  if (s == NULL) caml_raise_out_of_memory();
  v = caml_alloc_custom(&poll_ioset_ops, sizeof(poll_ioset *), 0, 1);
  Poll_ioset_val(v) = s;
  CAMLreturn(v);
}

value ol_ioset_set(value v_set, value v_fd, value v_token, value v_want)
{
  (void)v_token;
  poll_ioset *s = Poll_ioset_val(v_set);
  int fd = Int_val(v_fd);
  int w = Int_val(v_want);
  int idx = -1;
  for (int i = 0; i < s->len; i++) {
    if (s->fds[i].fd == fd) { idx = i; break; }
  }
  if (w == 0) {
    if (idx >= 0) {
      s->fds[idx] = s->fds[s->len - 1];
      s->len--;
    }
    return Val_unit;
  }
  short ev = (short)(((w & 1) ? POLLIN : 0) | ((w & 2) ? POLLOUT : 0));
  if (idx >= 0) {
    s->fds[idx].events = ev;
    return Val_unit;
  }
  if (s->len == s->cap) {
    int ncap = s->cap == 0 ? 64 : s->cap * 2;
    struct pollfd *nf = (struct pollfd *)realloc(s->fds, sizeof(struct pollfd) * (size_t)ncap);
    if (nf == NULL) caml_raise_out_of_memory();
    s->fds = nf;
    s->cap = ncap;
  }
  s->fds[s->len].fd = fd;
  s->fds[s->len].events = ev;
  s->fds[s->len].revents = 0;
  s->len++;
  return Val_unit;
}

value ol_ioset_wait(value v_set, value v_max, value v_timeout)
{
  CAMLparam3(v_set, v_max, v_timeout);
  CAMLlocal1(res);
  poll_ioset *s = Poll_ioset_val(v_set);
  intnat raw_n = Long_val(v_max);
  int max_n = raw_n < 1 ? 1 : (raw_n > 65536 ? 65536 : (int)raw_n);
  intnat raw_t = Long_val(v_timeout);
  int t = raw_t < 0 ? -1 : (raw_t > INT_MAX ? INT_MAX : (int)raw_t);
  int len = s->len;
  struct pollfd *snap = len > 0 ? (struct pollfd *)malloc(sizeof(struct pollfd) * (size_t)len) : NULL;
  if (len > 0 && snap == NULL) caml_raise_out_of_memory();
  if (len > 0) memcpy(snap, s->fds, sizeof(struct pollfd) * (size_t)len);

  caml_enter_blocking_section();
  int r = poll(snap, (nfds_t)len, t);
  int err = errno;
  caml_leave_blocking_section();

  if (r < 0) {
    free(snap);
    if (err == EINTR) CAMLreturn(caml_alloc(0, 0));
    unix_error(err, "poll", Nothing);
  }
  int limit = r < max_n ? r : max_n;
  int *out = limit > 0 ? (int *)malloc(sizeof(int) * 2 * (size_t)limit) : NULL;
  if (limit > 0 && out == NULL) { free(snap); caml_raise_out_of_memory(); }
  int count = 0;
  for (int i = 0; i < len && count < limit; i++) {
    short re = snap[i].revents;
    if (re != 0) {
      int f = 0;
      if (re & (POLLIN | POLLHUP | POLLERR | POLLNVAL)) f |= 1;
      if (re & (POLLOUT | POLLERR | POLLNVAL)) f |= 2;
      if (f != 0) {
        out[2 * count] = snap[i].fd;
        out[2 * count + 1] = f;
        count++;
      }
    }
  }
  free(snap);
  res = caml_alloc(2 * count, 0);
  for (int i = 0; i < count; i++) {
    Store_field(res, 2 * i, Val_int(out[2 * i]));
    Store_field(res, 2 * i + 1, Val_int(out[2 * i + 1]));
  }
  free(out);
  CAMLreturn(res);
}

#endif
