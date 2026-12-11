/* Pseudo-terminals for the desktop host: ConPTY on Windows, forkpty
   elsewhere.

   Each process gets a reader thread that turns what it prints, and its exit,
   into events on one queue, then wakes the host's main thread
   (the wake host_stubs.cpp registers with ol_set_wake: a message to its
   window, or webview_dispatch). The main thread drains the queue with
   ol_pty_poll; OCaml only ever runs there. Handles are never reused, so an
   event of a process that is gone names a handle the host no longer knows.
   The contracts: docs/language.md, "What is trusted", the desktop host. */

#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE /* pipe2 */
#endif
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

#include <stdio.h>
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

/* what wakes the host's main thread (host_stubs.cpp sets it when it is
   linked; without it, as in the self-test, the queue is only polled) */
static void (*volatile wake_hook)(void) = NULL;
void ol_set_wake(void (*f)(void)) { wake_hook = f; }
static void ol_wake(void) {
  void (*f)(void) = wake_hook;
  if (f) f();
}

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

/* ---------- for the self-test (Shim_selftest) ---------- */

/* one event, as a native would push it (its key or ticket through a C int) */
value ol_shim_push(value kind, value h, value data, value code) {
  ol_push_event(Int_val(kind), Int_val(h), String_val(data), caml_string_length(data), Int_val(code));
  return Val_unit;
}

/* [threads] threads at once, each pushing [per] notices (kind 2, its handle
   base + t, code i) and [per] pieces of output (kind 0, handle base + threads
   + t, the bytes "i,"), interleaved; returns at once */
struct burst { int base, t, threads, per; };

#ifdef _WIN32
static DWORD WINAPI burst_thread(LPVOID p)
#else
static void *burst_thread(void *p)
#endif
{
  struct burst *b = p;
  char buf[32];
  for (int i = 0; i < b->per; i++) {
    ol_push_event(EV_NOTICE, b->base + b->t, NULL, 0, i);
    int n = snprintf(buf, sizeof buf, "%d,", i);
    ol_push_event(EV_DATA, b->base + b->threads + b->t, buf, (size_t)n, 0);
  }
  free(b);
#ifdef _WIN32
  return 0;
#else
  return NULL;
#endif
}

value ol_shim_burst(value base, value threads, value per) {
  int n = Int_val(threads);
  for (int t = 0; t < n; t++) {
    struct burst *b = malloc(sizeof *b);
    if (!b) caml_failwith("out of memory");
    b->base = Int_val(base); b->t = t; b->threads = n; b->per = Int_val(per);
#ifdef _WIN32
    HANDLE th = CreateThread(NULL, 0, burst_thread, b, 0, NULL);
    if (!th) caml_failwith("CreateThread");
    CloseHandle(th);
#else
    pthread_t th;
    if (pthread_create(&th, NULL, burst_thread, b) != 0) caml_failwith("pthread_create");
    pthread_detach(th);
#endif
  }
  return Val_unit;
}

/* the self-test's helper, run in a terminal: its output is UTF-8 (a
   console's code page is the OEM one otherwise), and the terminal's size */
value ol_shim_console_utf8(value unit) {
#ifdef _WIN32
  SetConsoleOutputCP(CP_UTF8);
  SetConsoleCP(CP_UTF8);
#endif
  return unit;
}

value ol_shim_term_size(value unit) {
  CAMLparam1(unit);
  CAMLlocal1(r);
  int cols = -1, rows = -1;
#ifdef _WIN32
  CONSOLE_SCREEN_BUFFER_INFO bi;
  HANDLE out = CreateFileW(L"CONOUT$", GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, NULL,
                           OPEN_EXISTING, 0, NULL);
  if (out != INVALID_HANDLE_VALUE) {
    if (GetConsoleScreenBufferInfo(out, &bi)) {
      cols = bi.srWindow.Right - bi.srWindow.Left + 1;
      rows = bi.srWindow.Bottom - bi.srWindow.Top + 1;
    }
    CloseHandle(out);
  }
#else
  struct winsize ws;
  if (ioctl(0, TIOCGWINSZ, &ws) == 0) { cols = ws.ws_col; rows = ws.ws_row; }
#endif
  r = caml_alloc_tuple(2);
  Store_field(r, 0, Val_int(cols));
  Store_field(r, 1, Val_int(rows));
  CAMLreturn(r);
}

/* ---------- processes ---------- */

#define MAX_PTY 4096

/* a terminal's size in cells: both OSes keep it in 16 bits (a Windows
   COORD's SHORT, a winsize's unsigned short), and Windows' console host ends
   itself, and the process in it, at 32767 columns; out of 1..9999 it is
   clamped, never wrapped */
#define MAX_CELLS 9999
static int cells(value v) {
  intnat n = Long_val(v);
  return n < 1 ? 1 : n > MAX_CELLS ? MAX_CELLS : (int)n;
}

/* a terminal's handle, as OCaml's int: out of range is 0 (none), never a
   handle it is equal to modulo 2^32 */
static int handle(value v) {
  intnat n = Long_val(v);
  return n > 0 && n < MAX_PTY ? (int)n : 0;
}

/* the strings a process is started with go to the OS as C strings: one with
   a NUL byte in it would be cut there (and run something else) */
static void c_safe(value s, const char *what) {
  if (!caml_string_is_c_safe(s)) {
    char msg[96];
    snprintf(msg, sizeof msg, "the %s has a NUL byte in it", what);
    caml_failwith(msg);
  }
}
static void c_safe_all(value cmd, value cwd, value extra) {
  c_safe(cmd, "command");
  c_safe(cwd, "folder");
  for (value l = extra; l != Val_emptylist; l = Field(l, 1)) c_safe(Field(l, 0), "environment");
}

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
  SRWLOCK pc_lock;
};
static struct pty ptys[MAX_PTY];
static int next_h = 1;

static void close_console(struct pty *t) {
  AcquireSRWLockExclusive(&t->pc_lock);
  if (InterlockedExchange(&t->closed, 1) == 0) close_pc(t->pc);
  ReleaseSRWLockExclusive(&t->pc_lock);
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
  wchar_t *w = malloc(sizeof(wchar_t) * (size_t)(n > 0 ? n : 1));
  if (!w) caml_raise_out_of_memory();
  if (n > 0) MultiByteToWideChar(CP_UTF8, 0, s, -1, w, n); else w[0] = 0;
  return w;
}

/* the parent's environment, without the variables [extra] sets, then [extra] */
static wchar_t *env_block(value extra) {
  wchar_t *base = GetEnvironmentStringsW();
  if (!base) caml_failwith("GetEnvironmentStringsW");
  size_t cap = 4096, len = 0;
  wchar_t *out = malloc(cap * sizeof(wchar_t));
  if (!out) { FreeEnvironmentStringsW(base); caml_raise_out_of_memory(); }
  #define PUT(str, n) do { while (len + (n) + 2 > cap) { cap *= 2; wchar_t *next = realloc(out, cap * sizeof(wchar_t)); if (!next) { free(out); FreeEnvironmentStringsW(base); caml_raise_out_of_memory(); } out = next; } \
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
  c_safe_all(cmd, cwd, extra);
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
  InitializeSRWLock(&t->pc_lock);
  HANDLE in_r, out_w;
  if (!CreatePipe(&in_r, &t->in_w, NULL, 0)) caml_failwith("CreatePipe");
  if (!CreatePipe(&t->out_r, &out_w, NULL, 0)) caml_failwith("CreatePipe");
  COORD size = { (SHORT)cells(cols), (SHORT)cells(rows) };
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
  if (!si.lpAttributeList) {
    close_pc(t->pc);
    CloseHandle(in_r); CloseHandle(out_w);
    CloseHandle(t->in_w); CloseHandle(t->out_r);
    caml_raise_out_of_memory();
  }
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
  int h = handle(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used || ptys[h].closed) return Val_unit;
  DWORD n;
  const char *p = String_val(data);
  size_t left = caml_string_length(data);
  while (left > 0) {
    DWORD chunk = left > 65536 ? 65536 : (DWORD)left;
    if (!WriteFile(ptys[h].in_w, p, chunk, &n, NULL) || n == 0) break;
    p += n;
    left -= (size_t)n;
  }
  return Val_unit;
}

value ol_pty_resize(value vh, value cols, value rows) {
  int h = handle(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used) return Val_unit;
  COORD size = { (SHORT)cells(cols), (SHORT)cells(rows) };
  struct pty *t = &ptys[h];
  AcquireSRWLockShared(&t->pc_lock);
  if (!t->closed && t->pc) resize_pc(t->pc, size);
  ReleaseSRWLockShared(&t->pc_lock);
  return Val_unit;
}

/* closing the console ends every process attached to it; on its own
   thread, since it can wait for the reader to drain */
value ol_pty_kill(value vh) {
  int h = handle(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used) return Val_unit;
  CloseHandle(CreateThread(NULL, 0, closer, &ptys[h], 0, NULL));
  return Val_unit;
}

/* after its exit event: the handles the main thread still holds */
value ol_pty_free(value vh) {
  int h = handle(vh);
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

/* Starting a process costs 10 to 40 ms on Windows (more with a virus
   scanner), and an app asks for dozens at once (a git status for each
   worktree): the main thread only prepares the job (pipes, strings) and a
   thread of its own starts the process and then reads it. A command that
   cannot start comes back as its exit event: code -1 and the reason, as
   exec_done documents. */
struct launch {
  struct job *j;
  HANDLE out_w, in_r, in_w, nul, std_in;
  wchar_t *wcmd, *wcwd, *env;
  char *input; size_t ilen;
};

/* one start at a time: many at once only fight the app's own thread for the
   processor, and each takes as long */
static SRWLOCK launch_lock = SRWLOCK_INIT;

static DWORD WINAPI job_launcher(LPVOID p) {
  struct launch *l = p;
  STARTUPINFOEXW si;
  memset(&si, 0, sizeof si);
  si.StartupInfo.cb = sizeof si;
  si.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
  si.StartupInfo.hStdInput = l->std_in; si.StartupInfo.hStdOutput = l->out_w; si.StartupInfo.hStdError = l->out_w;
  /* the command inherits its standard handles and nothing else: every other
     inheritable handle of the host (another job's pipe, the command line's
     sockets, a library's) would otherwise go to it too, and keep a pipe or
     a connection open while it runs */
  HANDLE inherit[2] = { l->out_w, l->std_in };
  SIZE_T bytes = 0;
  InitializeProcThreadAttributeList(NULL, 1, 0, &bytes);
  si.lpAttributeList = malloc(bytes);
  BOOL ok = FALSE;
  DWORD err = ERROR_NOT_ENOUGH_MEMORY;
  PROCESS_INFORMATION pi;
  memset(&pi, 0, sizeof pi);
  if (si.lpAttributeList) {
    InitializeProcThreadAttributeList(si.lpAttributeList, 1, 0, &bytes);
    UpdateProcThreadAttribute(si.lpAttributeList, 0, 0x00020002 /* PROC_THREAD_ATTRIBUTE_HANDLE_LIST */, inherit,
                              (l->std_in != INVALID_HANDLE_VALUE ? 2 : 1) * sizeof(HANDLE), NULL, NULL);
    AcquireSRWLockExclusive(&launch_lock);
    ok = CreateProcessW(NULL, l->wcmd, NULL, NULL, TRUE,
                        CREATE_NO_WINDOW | CREATE_UNICODE_ENVIRONMENT | EXTENDED_STARTUPINFO_PRESENT, l->env, l->wcwd,
                        &si.StartupInfo, &pi);
    err = GetLastError();
    ReleaseSRWLockExclusive(&launch_lock);
    DeleteProcThreadAttributeList(si.lpAttributeList);
    free(si.lpAttributeList);
  }
  free(l->wcmd); free(l->wcwd); free(l->env);
  CloseHandle(l->out_w);
  if (l->nul != INVALID_HANDLE_VALUE) CloseHandle(l->nul);
  if (l->in_r) CloseHandle(l->in_r);
  struct job *j = l->j;
  if (!ok) {
    CloseHandle(j->out_r);
    if (l->in_w) CloseHandle(l->in_w);
    char msg[128];
    snprintf(msg, sizeof msg, "could not start the command (Windows error %lu)", (unsigned long)err);
    ol_push_event(EV_EXEC, j->h, msg, strlen(msg), -1);
    free(l->input); free(j); free(l);
    return 0;
  }
  CloseHandle(pi.hThread);
  if (l->in_w) {
    struct feed *f = malloc(sizeof *f);
    if (f) {
      f->w = l->in_w; f->len = l->ilen; f->data = l->input;
      HANDLE th = CreateThread(NULL, 0, job_feeder, f, 0, NULL);
      if (th) CloseHandle(th);
      else { CloseHandle(l->in_w); free(l->input); free(f); }
    } else {
      CloseHandle(l->in_w);
      free(l->input);
    }
  } else free(l->input);
  j->proc = pi.hProcess;
  free(l);
  return job_reader(j);   /* this thread is the job's reader */
}

value ol_exec_spawn(value cmd, value cwd, value extra, value input) {
  CAMLparam4(cmd, cwd, extra, input);
  c_safe_all(cmd, cwd, extra);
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
  struct launch *l = malloc(sizeof *l);
  l->out_w = out_w; l->in_r = in_r; l->in_w = in_w; l->nul = nul;
  l->std_in = ilen > 0 ? in_r : nul;
  l->wcmd = wide(String_val(cmd));
  l->wcwd = caml_string_length(cwd) ? wide(String_val(cwd)) : NULL;
  l->env = env_block(extra);
  l->ilen = ilen;
  l->input = ilen ? malloc(ilen) : NULL;
  if (ilen) memcpy(l->input, String_val(input), ilen);
  struct job *j = malloc(sizeof *j);
  j->h = (int)InterlockedIncrement(&next_job);
  j->out_r = out_r; j->proc = NULL;
  l->j = j;
  int h = j->h;
  HANDLE th = CreateThread(NULL, 0, job_launcher, l, 0, NULL);
  if (!th) caml_failwith("CreateThread");
  CloseHandle(th);
  CAMLreturn(Val_int(h));
}

#else /* ---------- POSIX ---------- */

extern char **environ;

/* how a process ended: its exit status, 128 + the signal that ended it, or
   -1 (it could not be waited for) */
static int reap(pid_t pid) {
  int st = 0;
  pid_t r;
  while ((r = waitpid(pid, &st, 0)) < 0 && errno == EINTR) {}
  if (r != pid) return -1;
  return WIFEXITED(st) ? WEXITSTATUS(st) : WIFSIGNALED(st) ? 128 + WTERMSIG(st) : -1;
}

static size_t name_len(const char *e) {
  const char *q = strchr(e, '=');
  return q ? (size_t)(q - e) : strlen(e);
}

/* A child's environment, built before fork: the host's, without the
   variables [extra] sets, then [extra]. (The child of a process with threads
   may make only async-signal-safe calls until it execs; putenv may
   allocate, and a lock another thread held at the fork is never let go.) */
static char **child_env(value extra) {
  size_t n = 0, k = 0, m = 0;
  for (char **e = environ; *e; e++) n++;
  for (value l = extra; l != Val_emptylist; l = Field(l, 1)) k++;
  char **out = calloc(n + k + 1, sizeof *out);
  if (!out) caml_failwith("out of memory");
  for (char **e = environ; *e; e++) {
    size_t len = name_len(*e);
    int skip = 0;
    for (value l = extra; l != Val_emptylist; l = Field(l, 1)) {
      const char *x = String_val(Field(l, 0));
      if (name_len(x) == len && strncmp(x, *e, len) == 0) skip = 1;
    }
    if (!skip) out[m++] = strdup(*e);
  }
  for (value l = extra; l != Val_emptylist; l = Field(l, 1)) out[m++] = strdup(String_val(Field(l, 0)));
  out[m] = NULL;
  return out;
}

static void free_env(char **env) {
  for (char **e = env; *e; e++) free(*e);
  free(env);
}

/* the host's own ends of pipes and terminals go to no child */
static void cloexec(int fd) { fcntl(fd, F_SETFD, fcntl(fd, F_GETFD) | FD_CLOEXEC); }
static int pipe_cloexec(int p[2]) {
#ifdef __linux__
  return pipe2(p, O_CLOEXEC); /* at once: a dialog's popen may fork on another thread */
#else
  if (pipe(p) != 0) return -1;
  cloexec(p[0]); cloexec(p[1]);
  return 0;
#endif
}

/* ol_pty_kill against the reader's reaping */
static pthread_mutex_t kill_lock = PTHREAD_MUTEX_INITIALIZER;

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
  /* ended, not yet reaped: from here ol_pty_kill sends nothing (once it is
     reaped its pid, and so its group's, may be another process's) */
  siginfo_t si;
  while (waitid(P_PID, t->pid, &si, WEXITED | WNOWAIT) != 0 && errno == EINTR) {}
  pthread_mutex_lock(&kill_lock);
  t->gone = 1;
  pthread_mutex_unlock(&kill_lock);
  ol_push_event(EV_EXIT, h, NULL, 0, reap(t->pid));
  return NULL;
}

value ol_pty_spawn(value cmd, value cwd, value extra, value cols, value rows) {
  CAMLparam5(cmd, cwd, extra, cols, rows);
  c_safe_all(cmd, cwd, extra);
  if (next_h >= MAX_PTY) caml_failwith("too many processes");
  /* everything the child needs, made before fork */
  char *c = strdup(String_val(cmd));
  char *d = strdup(String_val(cwd));
  char **env = child_env(extra);
  char *argv[] = { "sh", "-c", c, NULL };
  struct winsize ws = { (unsigned short)cells(rows), (unsigned short)cells(cols), 0, 0 };
  int fd;
  pid_t pid = forkpty(&fd, NULL, NULL, &ws);
  if (pid == 0) {
    if (d[0]) (void)chdir(d);
    signal(SIGPIPE, SIG_DFL);
    execve("/bin/sh", argv, env);
    _exit(127);
  }
  free(c); free(d); free_env(env);
  if (pid < 0) caml_failwith("forkpty failed");
  /* no later child (another terminal, a command) holds this terminal open */
  cloexec(fd);
  int h = next_h++;
  struct pty *t = &ptys[h];
  t->used = 1; t->fd = fd; t->pid = pid; t->gone = 0;
  pthread_t th;
  if (pthread_create(&th, NULL, reader, t) != 0) {
    /* nothing would read it, or report its end */
    kill(-pid, SIGKILL);
    close(fd);
    t->used = 0;
    reap(pid);
    caml_failwith("could not start a thread for the terminal");
  }
  pthread_detach(th);
  CAMLreturn(Val_int(h));
}

value ol_pty_write(value vh, value data) {
  int h = handle(vh);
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
  int h = handle(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used || ptys[h].gone) return Val_unit;
  struct winsize ws = { (unsigned short)cells(rows), (unsigned short)cells(cols), 0, 0 };
  ioctl(ptys[h].fd, TIOCSWINSZ, &ws);
  return Val_unit;
}

/* the child leads its own session (forkpty): hang up its whole group */
value ol_pty_kill(value vh) {
  int h = handle(vh);
  if (h <= 0 || h >= MAX_PTY || !ptys[h].used) return Val_unit;
  pthread_mutex_lock(&kill_lock);
  if (!ptys[h].gone) kill(-ptys[h].pid, SIGHUP);
  pthread_mutex_unlock(&kill_lock);
  return Val_unit;
}

value ol_pty_free(value vh) {
  int h = handle(vh);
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
    if (buf && len + k > cap) {
      while (len + k > cap) cap *= 2;
      char *b = realloc(buf, cap);
      if (!b) { free(buf); buf = NULL; }
      else buf = b;
    }
    if (buf) { memcpy(buf + len, tmp, k); len += k; }
  }
  close(j->fd);
  int code = reap(j->pid);
  ol_push_event(EV_EXEC, j->h, buf, buf ? len : 0, code);
  free(buf); free(j);
  return NULL;
}

struct feed { int fd; char *data; size_t len; };

/* A command that exits without reading all its input: the write fails with
   EPIPE rather than SIGPIPE ending the host. Linux directs the signal to
   this blocked thread; macOS needs F_SETNOSIGPIPE on the input pipe below. */
static void *job_feeder(void *p) {
  struct feed *f = p;
  sigset_t pipe_sig;
  sigemptyset(&pipe_sig);
  sigaddset(&pipe_sig, SIGPIPE);
  pthread_sigmask(SIG_BLOCK, &pipe_sig, NULL);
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
  c_safe_all(cmd, cwd, extra);
  size_t ilen = caml_string_length(input);
  int ins[2] = { -1, -1 }, fds[2];
  if (ilen > 0 && pipe_cloexec(ins) != 0) caml_failwith("pipe failed");
#ifdef F_SETNOSIGPIPE
  /* Darwin may deliver a pipe's SIGPIPE to another thread in the process.
     Suppress it on this writer without changing the host's signal handlers
     or the behavior of child processes' stdout/stderr. */
  if (ilen > 0 && fcntl(ins[1], F_SETNOSIGPIPE, 1) < 0) {
    close(ins[0]); close(ins[1]);
    caml_failwith("cannot suppress input pipe SIGPIPE");
  }
#endif
  if (pipe_cloexec(fds) != 0) {
    if (ilen > 0) { close(ins[0]); close(ins[1]); }
    caml_failwith("pipe failed");
  }
  char *c = strdup(String_val(cmd));
  char *d = strdup(String_val(cwd));
  char **env = child_env(extra);
  char *argv[] = { "sh", "-c", c, NULL };
  pid_t pid = fork();
  if (pid == 0) {
    /* dup2 leaves the new descriptors open across exec; every other of the
       host's is close-on-exec */
    if (ilen > 0) dup2(ins[0], 0);
    else { int nul = open("/dev/null", O_RDONLY); if (nul >= 0) dup2(nul, 0); }
    dup2(fds[1], 1); dup2(fds[1], 2);
    if (d[0]) (void)chdir(d);
    signal(SIGPIPE, SIG_DFL);
    execve("/bin/sh", argv, env);
    _exit(127);
  }
  free(c); free(d); free_env(env);
  close(fds[1]);
  if (ilen > 0) close(ins[0]);
  if (pid < 0) {
    close(fds[0]);
    if (ilen > 0) close(ins[1]);
    caml_failwith("fork failed");
  }
  if (ilen > 0) {
    struct feed *f = malloc(sizeof *f);
    char *data = malloc(ilen);
    pthread_t th;
    if (f && data) {
      memcpy(data, String_val(input), ilen);
      f->fd = ins[1]; f->len = ilen; f->data = data;
    }
    if (!f || !data || pthread_create(&th, NULL, job_feeder, f) != 0) { close(ins[1]); free(data); free(f); }
    else pthread_detach(th);
  }
  pthread_mutex_lock(&job_lock);
  int h = next_job++;
  pthread_mutex_unlock(&job_lock);
  struct job *j = malloc(sizeof *j);
  pthread_t th;
  int started = 0;
  if (j) {
    j->h = h; j->fd = fds[0]; j->pid = pid;
    started = pthread_create(&th, NULL, job_reader, j) == 0;
  }
  if (started) pthread_detach(th);
  else {
    /* nothing would read it: it ends, and its end is still an event */
    kill(pid, SIGKILL);
    close(fds[0]);
    free(j);
    ol_push_event(EV_EXEC, h, NULL, 0, reap(pid));
  }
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
