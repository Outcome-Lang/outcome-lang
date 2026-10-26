/* Pseudo-terminals for the desktop host: ConPTY on Windows, forkpty
   elsewhere.

   Each process gets a reader thread that turns what it prints, and its exit,
   into events on one queue, then wakes the host's main thread
   (ol_wake, in host_stubs.cpp: webview_dispatch). The main thread drains the
   queue with ol_pty_poll; OCaml only ever runs there. Handles are never
   reused, so an event of a process that is gone names a handle the host no
   longer knows. */

#ifdef _WIN32
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0A00
#endif
#include <windows.h>
#else
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <sys/ioctl.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <util.h>
#else
#include <pty.h>
#endif
#endif

#include <stdlib.h>
#include <string.h>

#include <caml/alloc.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>

/* ---------- the event queue ---------- */

enum { EV_DATA = 0, EV_EXIT = 1, EV_NOTICE = 2, EV_FOCUS = 3, EV_EXEC = 4 };

struct event {
  int kind, h, code;
  char *data;
  size_t len;
  struct event *next;
};

static struct event *q_head = NULL, *q_tail = NULL;
static int q_waking = 0; /* a wake is on its way: one is enough */

#ifdef _WIN32
static CRITICAL_SECTION q_lock;
static INIT_ONCE q_once = INIT_ONCE_STATIC_INIT;
static BOOL CALLBACK q_init(PINIT_ONCE o, PVOID p, PVOID *c) {
  (void)o; (void)p; (void)c;
  InitializeCriticalSection(&q_lock);
  return TRUE;
}
static void lock(void) { InitOnceExecuteOnce(&q_once, q_init, NULL, NULL); EnterCriticalSection(&q_lock); }
static void unlock(void) { LeaveCriticalSection(&q_lock); }
#else
static pthread_mutex_t q_lock = PTHREAD_MUTEX_INITIALIZER;
static void lock(void) { pthread_mutex_lock(&q_lock); }
static void unlock(void) { pthread_mutex_unlock(&q_lock); }
#endif

extern void ol_wake(void); /* host_stubs.cpp */

/* from any thread */
void ol_push_event(int kind, int h, const char *data, size_t len, int code) {
  struct event *e = malloc(sizeof *e);
  if (!e) return;
  e->kind = kind; e->h = h; e->code = code; e->next = NULL; e->len = len;
  e->data = NULL;
  if (len > 0) {
    e->data = malloc(len);
    if (!e->data) { free(e); return; }
    memcpy(e->data, data, len);
  }
  int wake;
  lock();
  if (q_tail) q_tail->next = e; else q_head = e;
  q_tail = e;
  wake = !q_waking;
  q_waking = 1;
  unlock();
  if (wake) ol_wake();
}

/* (kind, handle, code, data) list, oldest first; consecutive output of one
   process is joined */
value ol_pty_poll(value unit) {
  CAMLparam1(unit);
  CAMLlocal4(list, cell, tup, s);
  struct event *e;
  lock();
  e = q_head;
  q_head = q_tail = NULL;
  q_waking = 0;
  unlock();
  /* build the list back to front */
  struct event *rev = NULL;
  while (e) { struct event *n = e->next; e->next = rev; rev = e; e = n; }
  list = Val_emptylist;
  while (rev) {
    struct event *x = rev;
    rev = rev->next;
    /* join runs of output, newest first here: x comes after rev's head */
    size_t total = x->len;
    struct event *run = rev;
    if (x->kind == EV_DATA)
      while (run && run->kind == EV_DATA && run->h == x->h) { total += run->len; run = run->next; }
    s = caml_alloc_string(total);
    if (x->kind == EV_DATA && run != rev) {
      /* the run, oldest first, is ...rev (reversed): fill from the end */
      size_t at = total - x->len;
      memcpy((char *)Bytes_val(s) + at, x->data, x->len);
      struct event *y = rev;
      while (y != run) {
        at -= y->len;
        memcpy((char *)Bytes_val(s) + at, y->data, y->len);
        struct event *n = y->next;
        free(y->data); free(y);
        y = n;
      }
      rev = run;
    } else if (x->len) memcpy(Bytes_val(s), x->data, x->len);
    tup = caml_alloc_tuple(4);
    Store_field(tup, 0, Val_int(x->kind));
    Store_field(tup, 1, Val_int(x->h));
    Store_field(tup, 2, Val_int(x->code));
    Store_field(tup, 3, s);
    cell = caml_alloc(2, 0);
    Store_field(cell, 0, tup);
    Store_field(cell, 1, list);
    list = cell;
    free(x->data); free(x);
  }
  CAMLreturn(list);
}

/* ---------- processes ---------- */

#define MAX_PTY 4096

#ifdef _WIN32

typedef void *ol_hpcon;
typedef HRESULT(WINAPI *create_pc_t)(COORD, HANDLE, HANDLE, DWORD, ol_hpcon *);
typedef HRESULT(WINAPI *resize_pc_t)(ol_hpcon, COORD);
typedef void(WINAPI *close_pc_t)(ol_hpcon);
static create_pc_t create_pc;
static resize_pc_t resize_pc;
static close_pc_t close_pc;

struct pty {
  int used;
  ol_hpcon pc;
  HANDLE in_w, out_r, proc;
  volatile LONG closed;
};
static struct pty ptys[MAX_PTY];
static int next_h = 1;

static void close_console(struct pty *t) {
  if (InterlockedExchange(&t->closed, 1) == 0) close_pc(t->pc);
}

/* the console stays open after its process exits until it is closed, and
   only then does the output pipe end: closing it once the process is gone
   lets the reader drain the last output and see the end */
static DWORD WINAPI waiter(LPVOID p) {
  struct pty *t = p;
  WaitForSingleObject(t->proc, INFINITE);
  close_console(t);
  return 0;
}

static DWORD WINAPI reader(LPVOID p) {
  struct pty *t = p;
  int h = (int)(t - ptys);
  char buf[16384];
  DWORD n;
  while (ReadFile(t->out_r, buf, sizeof buf, &n, NULL) && n > 0) ol_push_event(EV_DATA, h, buf, n, 0);
  DWORD code = 0;
  WaitForSingleObject(t->proc, INFINITE);
  GetExitCodeProcess(t->proc, &code);
  ol_push_event(EV_EXIT, h, NULL, 0, (int)code);
  return 0;
}

static DWORD WINAPI closer(LPVOID p) {
  close_console(p);
  return 0;
}

static wchar_t *wide(const char *s) {
  int n = MultiByteToWideChar(CP_UTF8, 0, s, -1, NULL, 0);
  wchar_t *w = malloc(sizeof(wchar_t) * (n > 0 ? n : 1));
  if (n > 0) MultiByteToWideChar(CP_UTF8, 0, s, -1, w, n); else w[0] = 0;
  return w;
}

/* the parent's environment, without the variables [extra] sets, then [extra] */
static wchar_t *env_block(value extra) {
  wchar_t *base = GetEnvironmentStringsW();
  size_t cap = 4096, len = 0;
  wchar_t *out = malloc(cap * sizeof(wchar_t));
  #define PUT(str, n) do { while (len + (n) + 2 > cap) { cap *= 2; out = realloc(out, cap * sizeof(wchar_t)); } \
                           memcpy(out + len, (str), (n) * sizeof(wchar_t)); len += (n); out[len++] = 0; } while (0)
  for (wchar_t *e = base; *e; e += wcslen(e) + 1) {
    int skip = 0;
    for (value l = extra; l != Val_emptylist; l = Field(l, 1)) {
      wchar_t *x = wide(String_val(Field(l, 0)));
      wchar_t *eq = wcschr(x, L'=');
      size_t k = eq ? (size_t)(eq - x) + 1 : wcslen(x);
      if (_wcsnicmp(e, x, k) == 0) skip = 1;
      free(x);
    }
    if (!skip) PUT(e, wcslen(e));
  }
  for (value l = extra; l != Val_emptylist; l = Field(l, 1)) {
    wchar_t *x = wide(String_val(Field(l, 0)));
    PUT(x, wcslen(x));
    free(x);
  }
  out[len++] = 0;
  #undef PUT
  FreeEnvironmentStringsW(base);
  return out;
}

value ol_pty_spawn(value cmd, value cwd, value extra, value cols, value rows) {
  CAMLparam5(cmd, cwd, extra, cols, rows);
  if (!create_pc) {
    HMODULE k = GetModuleHandleW(L"kernel32.dll");
    create_pc = (create_pc_t)(void *)GetProcAddress(k, "CreatePseudoConsole");
    resize_pc = (resize_pc_t)(void *)GetProcAddress(k, "ResizePseudoConsole");
    close_pc = (close_pc_t)(void *)GetProcAddress(k, "ClosePseudoConsole");
    if (!create_pc || !resize_pc || !close_pc) caml_failwith("this Windows has no pseudo-consoles (ConPTY needs Windows 10 1809 or later)");
  }
  if (next_h >= MAX_PTY) caml_failwith("too many processes");
  int h = next_h++;
  struct pty *t = &ptys[h];
  memset(t, 0, sizeof *t);
  HANDLE in_r, out_w;
  if (!CreatePipe(&in_r, &t->in_w, NULL, 0)) caml_failwith("CreatePipe");
  if (!CreatePipe(&t->out_r, &out_w, NULL, 0)) caml_failwith("CreatePipe");
  COORD size = { (SHORT)Int_val(cols), (SHORT)Int_val(rows) };
  if (FAILED(create_pc(size, in_r, out_w, 0, &t->pc))) caml_failwith("CreatePseudoConsole");
  STARTUPINFOEXW si;
  memset(&si, 0, sizeof si);
  si.StartupInfo.cb = sizeof si;
  /* no inherited standard handles: with the host's own redirected (a pipe,
     a file), the child would write there instead of to the console */
  si.StartupInfo.dwFlags = STARTF_USESTDHANDLES;

  SIZE_T bytes = 0;
  InitializeProcThreadAttributeList(NULL, 1, 0, &bytes);
  si.lpAttributeList = malloc(bytes);
  InitializeProcThreadAttributeList(si.lpAttributeList, 1, 0, &bytes);
  UpdateProcThreadAttribute(si.lpAttributeList, 0, 0x00020016 /* PROC_THREAD_ATTRIBUTE_PSEUDOCONSOLE */, t->pc,
                            sizeof t->pc, NULL, NULL);
  wchar_t *wcmd = wide(String_val(cmd));
  wchar_t *wcwd = caml_string_length(cwd) ? wide(String_val(cwd)) : NULL;
  wchar_t *env = env_block(extra);
  PROCESS_INFORMATION pi;
  BOOL ok = CreateProcessW(NULL, wcmd, NULL, NULL, FALSE, EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT,
                           env, wcwd, &si.StartupInfo, &pi);
  DWORD err = GetLastError();
  free(wcmd); free(wcwd); free(env);
  DeleteProcThreadAttributeList(si.lpAttributeList);
  free(si.lpAttributeList);
  CloseHandle(in_r);
  CloseHandle(out_w);
  if (!ok) {
    close_pc(t->pc);
    CloseHandle(t->in_w); CloseHandle(t->out_r);
    char msg[128];
    snprintf(msg, sizeof msg, "could not start the process (Windows error %lu)", (unsigned long)err);
    caml_failwith(msg);
  }
  CloseHandle(pi.hThread);
  t->proc = pi.hProcess;
  t->used = 1;
  CloseHandle(CreateThread(NULL, 0, reader, t, 0, NULL));
  CloseHandle(CreateThread(NULL, 0, waiter, t, 0, NULL));
  CAMLreturn(Val_int(h));
}

value ol_pty_write(value vh, value data) {
  int h = Int_val(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used || ptys[h].closed) return Val_unit;
  DWORD n;
  const char *p = String_val(data);
  size_t left = caml_string_length(data);
  while (left > 0 && WriteFile(ptys[h].in_w, p, (DWORD)left, &n, NULL) && n > 0) { p += n; left -= n; }
  return Val_unit;
}

value ol_pty_resize(value vh, value cols, value rows) {
  int h = Int_val(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used || ptys[h].closed) return Val_unit;
  COORD size = { (SHORT)Int_val(cols), (SHORT)Int_val(rows) };
  resize_pc(ptys[h].pc, size);
  return Val_unit;
}

/* closing the console ends every process attached to it; on its own
   thread, since it can wait for the reader to drain */
value ol_pty_kill(value vh) {
  int h = Int_val(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used) return Val_unit;
  CloseHandle(CreateThread(NULL, 0, closer, &ptys[h], 0, NULL));
  return Val_unit;
}

/* after its exit event: the handles the main thread still holds */
value ol_pty_free(value vh) {
  int h = Int_val(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used) return Val_unit;
  ptys[h].used = 0;
  CloseHandle(ptys[h].in_w);
  /* the reader closes nothing: it may still be draining; the pipe and the
     process handle go with the process (a few handles per closed tab) */
  return Val_unit;
}

/* ---------- commands run to completion (exec) ----------

   No terminal: the command's standard output and error go to one pipe, read
   to the end (at most EXEC_MAX bytes kept), and its exit comes back as one
   event with everything it printed. Its standard input is the text given
   (none: empty). Jobs are numbered apart from terminals. */

#define EXEC_MAX (4 * 1024 * 1024)
static volatile LONG next_job = 1;

struct job { int h; HANDLE out_r, proc; };
struct feed { HANDLE w; char *data; size_t len; };

static DWORD WINAPI job_feeder(LPVOID p) {
  struct feed *f = p;
  const char *q = f->data;
  size_t left = f->len;
  DWORD n;
  while (left > 0 && WriteFile(f->w, q, (DWORD)(left > 65536 ? 65536 : left), &n, NULL) && n > 0) { q += n; left -= n; }
  CloseHandle(f->w);
  free(f->data); free(f);
  return 0;
}

static DWORD WINAPI job_reader(LPVOID p) {
  struct job *j = p;
  size_t cap = 4096, len = 0;
  char *buf = malloc(cap);
  char tmp[8192];
  DWORD n;
  while (ReadFile(j->out_r, tmp, sizeof tmp, &n, NULL) && n > 0) {
    if (len + n > EXEC_MAX) n = (DWORD)(EXEC_MAX > len ? EXEC_MAX - len : 0);
    if (len + n > cap) { while (len + n > cap) cap *= 2; buf = realloc(buf, cap); }
    memcpy(buf + len, tmp, n); len += n;
  }
  DWORD code = 0;
  WaitForSingleObject(j->proc, INFINITE);
  GetExitCodeProcess(j->proc, &code);
  CloseHandle(j->proc); CloseHandle(j->out_r);
  ol_push_event(EV_EXEC, j->h, buf, len, (int)code);
  free(buf); free(j);
  return 0;
}

value ol_exec_spawn(value cmd, value cwd, value extra, value input) {
  CAMLparam4(cmd, cwd, extra, input);
  SECURITY_ATTRIBUTES sa = { sizeof sa, NULL, TRUE };
  HANDLE out_r, out_w, in_r = NULL, in_w = NULL;
  if (!CreatePipe(&out_r, &out_w, &sa, 0)) caml_failwith("CreatePipe");
  SetHandleInformation(out_r, HANDLE_FLAG_INHERIT, 0);
  size_t ilen = caml_string_length(input);
  HANDLE nul = INVALID_HANDLE_VALUE;
  if (ilen > 0) {
    if (!CreatePipe(&in_r, &in_w, &sa, 0)) caml_failwith("CreatePipe");
    SetHandleInformation(in_w, HANDLE_FLAG_INHERIT, 0);
  } else
    nul = CreateFileW(L"NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, &sa, OPEN_EXISTING, 0, NULL);
  STARTUPINFOW si;
  memset(&si, 0, sizeof si);
  si.cb = sizeof si;
  si.dwFlags = STARTF_USESTDHANDLES;
  si.hStdInput = ilen > 0 ? in_r : nul; si.hStdOutput = out_w; si.hStdError = out_w;
  wchar_t *wcmd = wide(String_val(cmd));
  wchar_t *wcwd = caml_string_length(cwd) ? wide(String_val(cwd)) : NULL;
  wchar_t *env = env_block(extra);
  PROCESS_INFORMATION pi;
  BOOL ok = CreateProcessW(NULL, wcmd, NULL, NULL, TRUE, CREATE_NO_WINDOW | CREATE_UNICODE_ENVIRONMENT, env, wcwd, &si, &pi);
  DWORD err = GetLastError();
  free(wcmd); free(wcwd); free(env);
  CloseHandle(out_w);
  if (nul != INVALID_HANDLE_VALUE) CloseHandle(nul);
  if (in_r) CloseHandle(in_r);
  if (!ok) {
    CloseHandle(out_r);
    if (in_w) CloseHandle(in_w);
    char msg[128];
    snprintf(msg, sizeof msg, "could not start the command (Windows error %lu)", (unsigned long)err);
    caml_failwith(msg);
  }
  CloseHandle(pi.hThread);
  if (in_w) {
    struct feed *f = malloc(sizeof *f);
    f->w = in_w; f->len = ilen; f->data = malloc(ilen);
    memcpy(f->data, String_val(input), ilen);
    CloseHandle(CreateThread(NULL, 0, job_feeder, f, 0, NULL));
  }
  struct job *j = malloc(sizeof *j);
  j->h = (int)InterlockedIncrement(&next_job);
  j->out_r = out_r; j->proc = pi.hProcess;
  int h = j->h;
  CloseHandle(CreateThread(NULL, 0, job_reader, j, 0, NULL));
  CAMLreturn(Val_int(h));
}

#else /* ---------- POSIX ---------- */

struct pty {
  int used, fd;
  pid_t pid;
  volatile int gone;
};
static struct pty ptys[MAX_PTY];
static int next_h = 1;

/* What a process prints comes in pieces as small as it writes them (a
   shell's prompt: dozens), and the host draws its terminal after each event.
   So a piece waits up to 3 ms for the next, and they go as one (as Windows'
   console host does). */
static void *reader(void *p) {
  struct pty *t = p;
  int h = (int)(t - ptys);
  static const size_t cap = 65536;
  char *buf = malloc(cap);
  for (;;) {
    ssize_t n = read(t->fd, buf, cap);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) break; /* EIO once the last process holding the terminal is gone */
    size_t len = (size_t)n;
    struct pollfd pf = { t->fd, POLLIN, 0 };
    while (len < cap && poll(&pf, 1, 3) > 0 && (pf.revents & POLLIN)) {
      ssize_t m = read(t->fd, buf + len, cap - len);
      if (m < 0 && errno == EINTR) continue;
      if (m <= 0) break;
      len += (size_t)m;
    }
    ol_push_event(EV_DATA, h, buf, len, 0);
  }
  free(buf);
  int st = 0, code = -1;
  if (waitpid(t->pid, &st, 0) == t->pid) code = WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);
  t->gone = 1;
  ol_push_event(EV_EXIT, h, NULL, 0, code);
  return NULL;
}

value ol_pty_spawn(value cmd, value cwd, value extra, value cols, value rows) {
  CAMLparam5(cmd, cwd, extra, cols, rows);
  if (next_h >= MAX_PTY) caml_failwith("too many processes");
  /* everything the child needs, copied before fork */
  char *c = strdup(String_val(cmd));
  char *d = strdup(String_val(cwd));
  int n = 0;
  for (value l = extra; l != Val_emptylist; l = Field(l, 1)) n++;
  char **env = calloc(n + 1, sizeof *env);
  n = 0;
  for (value l = extra; l != Val_emptylist; l = Field(l, 1)) env[n++] = strdup(String_val(Field(l, 0)));
  struct winsize ws = { (unsigned short)Int_val(rows), (unsigned short)Int_val(cols), 0, 0 };
  int fd;
  pid_t pid = forkpty(&fd, NULL, NULL, &ws);
  if (pid < 0) caml_failwith("forkpty failed");
  if (pid == 0) {
    if (d[0]) (void)chdir(d);
    for (int i = 0; env[i]; i++) putenv(env[i]);
    signal(SIGPIPE, SIG_DFL);
    execl("/bin/sh", "sh", "-c", c, (char *)NULL);
    _exit(127);
  }
  free(c); free(d);
  for (int i = 0; env[i]; i++) free(env[i]);
  free(env);
  int h = next_h++;
  struct pty *t = &ptys[h];
  t->used = 1; t->fd = fd; t->pid = pid; t->gone = 0;
  pthread_t th;
  pthread_create(&th, NULL, reader, t);
  pthread_detach(th);
  CAMLreturn(Val_int(h));
}

value ol_pty_write(value vh, value data) {
  int h = Int_val(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used || ptys[h].gone) return Val_unit;
  const char *p = String_val(data);
  size_t left = caml_string_length(data);
  while (left > 0) {
    ssize_t n = write(ptys[h].fd, p, left);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) break;
    p += n; left -= (size_t)n;
  }
  return Val_unit;
}

value ol_pty_resize(value vh, value cols, value rows) {
  int h = Int_val(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used || ptys[h].gone) return Val_unit;
  struct winsize ws = { (unsigned short)Int_val(rows), (unsigned short)Int_val(cols), 0, 0 };
  ioctl(ptys[h].fd, TIOCSWINSZ, &ws);
  return Val_unit;
}

/* the child leads its own session (forkpty): hang up its whole group */
value ol_pty_kill(value vh) {
  int h = Int_val(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used || ptys[h].gone) return Val_unit;
  kill(-ptys[h].pid, SIGHUP);
  return Val_unit;
}

value ol_pty_free(value vh) {
  int h = Int_val(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used) return Val_unit;
  ptys[h].used = 0;
  close(ptys[h].fd);
  return Val_unit;
}

/* ---------- commands run to completion (exec), as on Windows ---------- */

#define EXEC_MAX (4 * 1024 * 1024)
static int next_job = 1;
static pthread_mutex_t job_lock = PTHREAD_MUTEX_INITIALIZER;

struct job { int h, fd; pid_t pid; };

static void *job_reader(void *p) {
  struct job *j = p;
  size_t cap = 4096, len = 0;
  char *buf = malloc(cap);
  char tmp[8192];
  for (;;) {
    ssize_t n = read(j->fd, tmp, sizeof tmp);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) break;
    size_t k = (size_t)n;
    if (len + k > EXEC_MAX) k = EXEC_MAX > len ? EXEC_MAX - len : 0;
    if (len + k > cap) { while (len + k > cap) cap *= 2; buf = realloc(buf, cap); }
    memcpy(buf + len, tmp, k); len += k;
  }
  close(j->fd);
  int st = 0, code = -1;
  if (waitpid(j->pid, &st, 0) == j->pid) code = WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);
  ol_push_event(EV_EXEC, j->h, buf, len, code);
  free(buf); free(j);
  return NULL;
}

struct feed { int fd; char *data; size_t len; };

static void *job_feeder(void *p) {
  struct feed *f = p;
  size_t off = 0;
  while (off < f->len) {
    ssize_t n = write(f->fd, f->data + off, f->len - off);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) break;
    off += (size_t)n;
  }
  close(f->fd);
  free(f->data); free(f);
  return NULL;
}

value ol_exec_spawn(value cmd, value cwd, value extra, value input) {
  CAMLparam4(cmd, cwd, extra, input);
  size_t ilen = caml_string_length(input);
  int ins[2] = { -1, -1 };
  if (ilen > 0 && pipe(ins) != 0) caml_failwith("pipe failed");
  char *c = strdup(String_val(cmd));
  char *d = strdup(String_val(cwd));
  int n = 0;
  for (value l = extra; l != Val_emptylist; l = Field(l, 1)) n++;
  char **env = calloc(n + 1, sizeof *env);
  n = 0;
  for (value l = extra; l != Val_emptylist; l = Field(l, 1)) env[n++] = strdup(String_val(Field(l, 0)));
  int fds[2];
  if (pipe(fds) != 0) caml_failwith("pipe failed");
  pid_t pid = fork();
  if (pid < 0) caml_failwith("fork failed");
  if (pid == 0) {
    if (ilen > 0) { dup2(ins[0], 0); close(ins[0]); close(ins[1]); }
    else { int nul = open("/dev/null", O_RDONLY); if (nul >= 0) dup2(nul, 0); }
    dup2(fds[1], 1); dup2(fds[1], 2);
    close(fds[0]); close(fds[1]);
    if (d[0]) (void)chdir(d);
    for (int i = 0; env[i]; i++) putenv(env[i]);
    execl("/bin/sh", "sh", "-c", c, (char *)NULL);
    _exit(127);
  }
  close(fds[1]);
  if (ilen > 0) {
    close(ins[0]);
    struct feed *f = malloc(sizeof *f);
    f->fd = ins[1]; f->len = ilen; f->data = malloc(ilen);
    memcpy(f->data, String_val(input), ilen);
    pthread_t th;
    if (pthread_create(&th, NULL, job_feeder, f) == 0) pthread_detach(th);
    else { close(ins[1]); free(f->data); free(f); }
  }
  free(c); free(d);
  for (int i = 0; env[i]; i++) free(env[i]);
  free(env);
  struct job *j = malloc(sizeof *j);
  pthread_mutex_lock(&job_lock);
  j->h = next_job++;
  pthread_mutex_unlock(&job_lock);
  j->fd = fds[0]; j->pid = pid;
  int h = j->h;
  pthread_t th;
  pthread_create(&th, NULL, job_reader, j);
  pthread_detach(th);
  CAMLreturn(Val_int(h));
}

#endif

/* removes a variable from the environment children inherit */
value ol_unsetenv(value name) {
#ifdef _WIN32
  SetEnvironmentVariableA(String_val(name), NULL);
  _putenv_s(String_val(name), "");
#else
  unsetenv(String_val(name));
#endif
  return Val_unit;
}
