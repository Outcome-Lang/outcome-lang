// The desktop host's windows: native windows with the OS's own web view
// (WebView2 on Windows, WKWebView on macOS, WebKitGTK on Linux), through the
// webview library (vendor/webview.h, MIT). Each draws the app's page; the
// app's ticks run in OCaml.
//
// On Windows and Linux, OCaml runs only on the main thread, which is the
// windows' thread. While the windows' loop runs, the runtime is released (a
// blocking section); a call from a page, or a wake from a process's reader
// thread (ol_wake), takes it back for the callback. On macOS, OCaml runs on
// a thread of its own and never on the main thread (see "macOS: OCaml off
// the main thread" below).
// Also OS notifications, the folder dialog, and windows the user closes
// (event 6, with the window's id), which the app hears of unless it was the
// last: closing that one ends the loop, and the app.

#include "webview.h"

#include <cstdlib>
#include <cstring>
#include <deque>
#include <functional>
#include <map>
#include <string>

extern "C" {
#include <caml/alloc.h>
#include <caml/callback.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <caml/signals.h>
void ol_push_event(int kind, int h, const char *data, size_t len, int code);
void ol_set_wake(void (*f)(void));
}

#ifdef _WIN32
#include <shlobj.h>
#include <cstdio>
#include <fcntl.h>
#include <io.h>
#include <commctrl.h>
#include <shellapi.h>
#include <shobjidl.h>
#else
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>
extern char **environ;
#endif
#ifdef __APPLE__
#include <dispatch/dispatch.h>
#include <objc/message.h>
#include <objc/runtime.h>
#endif

static const int EV_CLOSED = 6;

// a window the user closed: its id, as text (an id may not fit an int)
static void push_closed(intnat wid) {
  char buf[32];
  int n = snprintf(buf, sizeof buf, "%lld", (long long)wid);
  ol_push_event(EV_CLOSED, 0, buf, (size_t)n, 0);
}

static std::map<intnat, webview_t> wins; // the open windows, by the app's id for them
static webview_t first_wv = nullptr;   // the first window made (dispatch, off Windows)
static bool blocking = false;          // the runtime is released: the windows' loop is running
static std::string app_icon;           // the app's icon, a PNG ("": none)
static bool frameless = false;         // windows without the OS's title bar (the page draws its own)

static webview_t win_of(intnat wid) {
  auto it = wins.find(wid);
  return it == wins.end() ? nullptr : it->second;
}

// a window to own dialogs and notifications when none is named
static webview_t any_win() { return wins.empty() ? nullptr : wins.begin()->second; }

// a callback into OCaml from the windows' loop, or from inside a call OCaml
// made (the runtime is then already held)
template <typename F> static void with_runtime(F f) {
  bool was = blocking;
  if (was) {
    caml_leave_blocking_section();
    blocking = false;
  }
  f();
  if (was) {
    blocking = true;
    caml_enter_blocking_section();
  }
}

struct bind_ctx {
  intnat wid;
  std::string name;
};

// the app's handlers, with the runtime held: a call from a window's page
// (OCaml gets "WID/NAME"), and a wake (events wait in the queue)
static void call_ocaml(const std::string &name, const std::string &sid, const std::string &sreq) {
  static const value *cb = nullptr;
  if (!cb) cb = caml_named_value("ol_wv_call");
  if (!cb) return;
  CAMLparam0();
  CAMLlocal3(a, b, c);
  a = caml_copy_string(name.c_str());
  b = caml_copy_string(sid.c_str());
  c = caml_copy_string(sreq.c_str());
  value r = caml_callback3_exn(*cb, a, b, c);
  if (Is_exception_result(r)) fprintf(stderr, "ol-desktop: a call from the page raised an exception\n");
  CAMLdrop;
}

static void wake_ocaml() {
  static const value *cb = nullptr;
  if (!cb) cb = caml_named_value("ol_wv_wake");
  if (!cb) return;
  value r = caml_callback_exn(*cb, Val_unit);
  if (Is_exception_result(r)) fprintf(stderr, "ol-desktop: handling an event raised an exception\n");
}

#ifdef __APPLE__
// ---------- macOS: OCaml off the main thread ----------
//
// The web view's JavaScriptCore keeps a garbage collector in this process.
// It pauses the threads that have used it (the main thread, WebKit's) and
// copies each one's stack, measured from the stack pointer to the start of
// the thread's stack. OCaml 5 runs OCaml code on stacks of its own,
// allocated elsewhere: a main thread paused in OCaml code measures a
// negative size, which wraps around to an enormous one, and JavaScriptCore
// ends the app as out of memory. So on macOS the app's OCaml runs on a
// thread of its own (ol_desktop.ml) and the main thread runs no OCaml at
// all, only the windows (ol_wv_host). They pass each other work: what OCaml
// asks of the windows goes to the main thread as jobs (on_main, later), and
// the pages' calls and the wakes go to OCaml's thread as events (ol_wv_run).

struct job {
  std::function<void()> f;
  bool *done; // set when it has run, for a caller that waits (nullptr: none waits)
};
struct host_ev {
  bool call; // a page's call; otherwise a wake
  std::string name, sid, req;
};

static pthread_mutex_t hl = PTHREAD_MUTEX_INITIALIZER; // everything below
static pthread_cond_t to_main = PTHREAD_COND_INITIALIZER;  // a job, or the loop may start
static pthread_cond_t job_done = PTHREAD_COND_INITIALIZER; // a job a caller waits for has run
static pthread_cond_t to_app = PTHREAD_COND_INITIALIZER;   // an event, or the windows are gone
static std::deque<job> jobs;
static std::deque<host_ev> evs;
static bool run_asked = false;   // OCaml's thread is in ol_wv_run: the windows' loop may start
static bool looping = false;     // the windows' loop runs: jobs reach it through the main queue
static bool drain_posted = false; // a drain is on the main queue: one is enough
static bool loop_ended = false;  // jobs asked from now on are dropped
static bool host_done = false;   // the windows are gone: ol_wv_run returns
static bool wake_queued = false; // a wake waits in evs: one is enough

// on the main thread: the jobs, oldest first
static void drain_jobs() {
  pthread_mutex_lock(&hl);
  drain_posted = false;
  while (!jobs.empty()) {
    job j = std::move(jobs.front());
    jobs.pop_front();
    pthread_mutex_unlock(&hl);
    j.f();
    pthread_mutex_lock(&hl);
    if (j.done) {
      *j.done = true;
      pthread_cond_broadcast(&job_done);
    }
  }
  pthread_mutex_unlock(&hl);
}

// f on the main thread; with wait, once it has run. Returns whether it ran
// (a job asked after the windows' loop ended is dropped). The runtime stays
// held while waiting: the main thread never needs it, and releasing it
// could raise (a signal's handler) while the main thread still writes to
// this frame.
static bool post(std::function<void()> f, bool wait) {
  if (pthread_main_np()) { // before OCaml's thread starts (the command line)
    f();
    return true;
  }
  bool done = false, kick = false;
  pthread_mutex_lock(&hl);
  if (loop_ended) {
    pthread_mutex_unlock(&hl);
    return false;
  }
  jobs.push_back(job{std::move(f), wait ? &done : nullptr});
  if (looping && !drain_posted) kick = drain_posted = true;
  pthread_cond_signal(&to_main); // the main thread before its loop
  pthread_mutex_unlock(&hl);
  if (kick) dispatch_async_f(dispatch_get_main_queue(), nullptr, [](void *) { drain_jobs(); });
  if (wait) {
    pthread_mutex_lock(&hl);
    while (!done) pthread_cond_wait(&job_done, &hl);
    pthread_mutex_unlock(&hl);
  }
  return true;
}

// what OCaml asks of the windows: run on the main thread, waited for or not
// (in order either way)
static bool on_main(std::function<void()> f) { return post(std::move(f), true); }
static void later(std::function<void()> f) { post(std::move(f), false); }

static void push_ev(host_ev e) {
  pthread_mutex_lock(&hl);
  if (e.call || !wake_queued) {
    if (!e.call) wake_queued = true;
    evs.push_back(std::move(e));
    pthread_cond_signal(&to_app);
  }
  pthread_mutex_unlock(&hl);
}

// from any thread (pty_stubs.c, the windows' loop): OCaml's thread handles the events
static void ol_wake(void) { push_ev(host_ev{false, {}, {}, {}}); }
#else
// elsewhere OCaml runs on the main thread, so a job runs at once
static bool on_main(std::function<void()> f) {
  f();
  return true;
}
static void later(std::function<void()> f) { f(); }

static void wake_now() { with_runtime([] { wake_ocaml(); }); }
#endif

// a call from a window's page
static void on_call(const char *id, const char *req, void *arg) {
  bind_ctx *ctx = (bind_ctx *)arg;
  std::string name = std::to_string(ctx->wid) + "/" + ctx->name, sid(id), sreq(req);
#ifdef __APPLE__
  push_ev(host_ev{true, name, sid, sreq});
#else
  with_runtime([&] { call_ocaml(name, sid, sreq); });
#endif
}

struct pick_req {
  intnat wid;
  int key;
  std::string title;
};

#ifdef _WIN32
// ---------- Windows: the host's own message window ----------
//
// Wakes, folder dialogs and freeing closed windows go through a message-only
// window of the host's: messages to a window are delivered by modal loops
// too (a drag, a dialog), and it outlives any of the app's windows.

static HWND msg_hwnd = nullptr;
static const UINT MSG_WAKE = WM_APP + 1, MSG_PICK = WM_APP + 2, MSG_FREE = WM_APP + 3;
static void pick_now(pick_req *r);
static void raise_hwnd(HWND hwnd);

// A window torn off (opened at the mouse while its button is down) follows
// the mouse until the button is let go, then comes to the front.
static const UINT_PTR FOLLOW_TIMER = 7;
static HWND follow_hwnd = nullptr;
static const int FOLLOW_DX = 150, FOLLOW_DY = 18; // the mouse on the title bar

static void follow_step() {
  if (!follow_hwnd || !IsWindow(follow_hwnd)) {
    KillTimer(msg_hwnd, FOLLOW_TIMER);
    follow_hwnd = nullptr;
    return;
  }
  POINT p;
  GetCursorPos(&p);
  SetWindowPos(follow_hwnd, HWND_TOP, p.x - FOLLOW_DX, p.y - FOLLOW_DY, 0, 0, SWP_NOSIZE | SWP_NOACTIVATE);
  if (!(GetAsyncKeyState(GetSystemMetrics(SM_SWAPBUTTON) ? VK_RBUTTON : VK_LBUTTON) & 0x8000)) {
    KillTimer(msg_hwnd, FOLLOW_TIMER);
    raise_hwnd(follow_hwnd);
    follow_hwnd = nullptr;
  }
}

// the app's icon, from its PNG (Vista and later read PNG icons)
static HICON icon_of(int size) {
  if (app_icon.empty()) return nullptr;
  return CreateIconFromResourceEx((PBYTE)app_icon.data(), (DWORD)app_icon.size(), TRUE, 0x00030000, size, size,
                                  LR_DEFAULTCOLOR);
}

static LRESULT CALLBACK msg_proc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
  switch (m) {
  case MSG_WAKE:
    wake_now();
    return 0;
  case MSG_PICK:
    pick_now((pick_req *)lp);
    return 0;
  case MSG_FREE:
    webview_destroy((webview_t)lp);
    return 0;
  case WM_TIMER:
    if (wp == FOLLOW_TIMER) follow_step();
    return 0;
  }
  return DefWindowProcW(h, m, wp, lp);
}

static void ensure_msg_window() {
  if (msg_hwnd) return;
  CoInitializeEx(nullptr, COINIT_APARTMENTTHREADED);
  WNDCLASSEXW wc{};
  wc.cbSize = sizeof wc;
  wc.hInstance = GetModuleHandleW(nullptr);
  wc.lpszClassName = L"ol_desktop_host";
  wc.lpfnWndProc = msg_proc;
  RegisterClassExW(&wc);
  msg_hwnd = CreateWindowExW(0, L"ol_desktop_host", nullptr, 0, 0, 0, 0, 0, HWND_MESSAGE, nullptr, wc.hInstance, nullptr);
}

// from any thread (pty_stubs.c): run the host's event handler on the main thread
static void ol_wake(void) {
  if (msg_hwnd) PostMessageW(msg_hwnd, MSG_WAKE, 0, 0);
}

// a window the user closes: the app hears of it (unless it is the last,
// which ends the loop), and its web view is freed after
static LRESULT CALLBACK win_proc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp, UINT_PTR, DWORD_PTR ref) {
  intnat wid = (intnat)ref;
  // frameless: the client area takes the title bar's place; the resize
  // borders (outside the visible window since Windows 10), the shadow and
  // the snapping stay
  if (msg == WM_NCCALCSIZE && wp && frameless) {
    NCCALCSIZE_PARAMS *pr = (NCCALCSIZE_PARAMS *)lp;
    LONG top = pr->rgrc[0].top;
    LRESULT r = DefSubclassProc(hwnd, msg, wp, lp);
    pr->rgrc[0].top = top;
    if (IsZoomed(hwnd)) // maximized, the window reaches past the screen by its border
      pr->rgrc[0].top += GetSystemMetrics(SM_CYFRAME) + GetSystemMetrics(SM_CXPADDEDBORDER);
    return r;
  }
  if (msg == WM_CLOSE && wins.size() > 1) {
    webview_t w = win_of(wid);
    if (w) {
      wins.erase(wid);
      push_closed(wid);
      PostMessageW(msg_hwnd, MSG_FREE, 0, (LPARAM)w);
    }
  }
  // a minimized window shows nothing: its page tells the host, which stops
  // drawing it and its terminals until it is restored (olhost._minimized)
  if (msg == WM_SIZE)
    if (webview_t w = win_of(wid))
      webview_eval(w, wp == SIZE_MINIMIZED ? "olhost._minimized(true)" : "olhost._minimized(false)");
  // the page's title bar shows whether it is maximized (olhost.maximized)
  if (msg == WM_SIZE && frameless)
    if (webview_t w = win_of(wid))
      webview_eval(w, wp == SIZE_MAXIMIZED ? "olhost._maximized(true)" : "olhost._maximized(false)");
  if (msg == WM_NCDESTROY) RemoveWindowSubclass(hwnd, win_proc, 2);
  return DefSubclassProc(hwnd, msg, wp, lp);
}

// ---------- Windows: notifications through the notification area ----------

static const UINT TRAY_MSG = WM_APP + 77;
static NOTIFYICONDATAW nid;
static bool tray = false;
static int last_key = 0;

static std::wstring wide(const char *s) {
  int n = MultiByteToWideChar(CP_UTF8, 0, s, -1, nullptr, 0);
  std::wstring w(n > 0 ? n - 1 : 0, L'\0');
  if (n > 1) MultiByteToWideChar(CP_UTF8, 0, s, -1, &w[0], n);
  return w;
}

static void raise_hwnd(HWND hwnd) {
  if (IsIconic(hwnd)) ShowWindow(hwnd, SW_RESTORE);
  SetForegroundWindow(hwnd);
}

static LRESULT CALLBACK tray_proc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp, UINT_PTR, DWORD_PTR) {
  if (msg == TRAY_MSG) {
    UINT ev = LOWORD(lp);
    if (ev == NIN_BALLOONUSERCLICK) {
      raise_hwnd(hwnd); // now, while the click lets this process come to the front
      ol_push_event(2, 0, nullptr, 0, last_key);
    } else if (ev == WM_LBUTTONUP || ev == NIN_SELECT) {
      raise_hwnd(hwnd);
    }
    return 0;
  }
  if (msg == WM_DESTROY && tray) {
    Shell_NotifyIconW(NIM_DELETE, &nid);
    tray = false;
  }
  if (msg == WM_NCDESTROY) RemoveWindowSubclass(hwnd, tray_proc, 1);
  return DefSubclassProc(hwnd, msg, wp, lp);
}

static void os_notify(const char *title, const char *body, int key, const char *app) {
  webview_t w = any_win();
  if (!w) return;
  HWND hwnd = (HWND)webview_get_window(w);
  if (!tray) {
    SetWindowSubclass(hwnd, tray_proc, 1, 0);
    memset(&nid, 0, sizeof nid);
    nid.cbSize = sizeof nid;
    nid.hWnd = hwnd;
    nid.uID = 1;
    nid.uFlags = NIF_ICON | NIF_MESSAGE | NIF_TIP;
    nid.uCallbackMessage = TRAY_MSG;
    nid.hIcon = icon_of(GetSystemMetrics(SM_CXSMICON));
    if (!nid.hIcon) nid.hIcon = LoadIconW(GetModuleHandleW(nullptr), MAKEINTRESOURCEW(1));
    if (!nid.hIcon) nid.hIcon = LoadIconW(nullptr, (LPCWSTR)IDI_APPLICATION);
    wcsncpy(nid.szTip, wide(app).c_str(), 127);
    Shell_NotifyIconW(NIM_ADD, &nid);
    nid.uVersion = NOTIFYICON_VERSION_4;
    Shell_NotifyIconW(NIM_SETVERSION, &nid);
    tray = true;
  }
  last_key = key;
  nid.uFlags = NIF_INFO;
  wcsncpy(nid.szInfoTitle, wide(title).c_str(), 63);
  nid.szInfoTitle[63] = 0;
  wcsncpy(nid.szInfo, wide(body[0] ? body : " ").c_str(), 255);
  nid.szInfo[255] = 0;
  nid.dwInfoFlags = NIIF_INFO;
  Shell_NotifyIconW(NIM_MODIFY, &nid);
  HWND fg = GetForegroundWindow();
  bool ours = false;
  for (auto &kv : wins) ours = ours || (HWND)webview_get_window(kv.second) == fg;
  if (!ours) {
    FLASHWINFO f = {sizeof f, hwnd, FLASHW_TRAY | FLASHW_TIMERNOFG, 0, 0};
    FlashWindowEx(&f);
  }
}

#else
// ---------- macOS and Linux ----------

#ifndef __APPLE__
static void ol_wake(void) {
  webview_t w = first_wv; // never freed off Windows
  if (w) webview_dispatch(w, [](webview_t, void *) { wake_now(); }, nullptr);
}
#endif

// A command the host starts and does not wait for (a notification, a web
// page) is waited for on a thread of its own: otherwise each would stay a
// zombie until the host ends.
static void *reaper(void *p) {
  int st;
  pid_t pid = (pid_t)(intptr_t)p;
  while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
  return nullptr;
}
static void reap_later(pid_t pid) {
  pthread_t th;
  if (pthread_create(&th, nullptr, reaper, (void *)(intptr_t)pid) == 0) pthread_detach(th);
}

// the system's notification command (with click callback on Linux via notify-send --action)
#ifndef __APPLE__
struct linux_notify_req {
  std::string title;
  std::string body;
  int key;
};
static void *linux_notify_thread(void *arg) {
  linux_notify_req *req = (linux_notify_req *)arg;
  int pipefd[2];
  if (pipe(pipefd) == 0) {
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDOUT_FILENO);
    posix_spawn_file_actions_addclose(&fa, pipefd[0]);
    posix_spawn_file_actions_addclose(&fa, pipefd[1]);
    const char *argv[] = {"notify-send", "--action=default=Open", "--wait", "--",
                          req->title.c_str(), req->body.c_str(), nullptr};
    pid_t pid;
    if (posix_spawnp(&pid, argv[0], &fa, nullptr, (char *const *)argv, environ) == 0) {
      close(pipefd[1]);
      char buf[64];
      std::string out;
      ssize_t n;
      while ((n = read(pipefd[0], buf, sizeof buf)) > 0) out.append(buf, (size_t)n);
      close(pipefd[0]);
      int st = 0;
      while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
      if (WIFEXITED(st) && WEXITSTATUS(st) == 0) {
        if (out.find("default") != std::string::npos) {
          ol_push_event(2, 0, nullptr, 0, req->key);
        }
        posix_spawn_file_actions_destroy(&fa);
        delete req;
        return nullptr;
      }
    } else {
      close(pipefd[0]);
      close(pipefd[1]);
    }
    posix_spawn_file_actions_destroy(&fa);
  }
  // Fallback for older notify-send without --action/--wait
  const char *fallback[] = {"notify-send", "--", req->title.c_str(), req->body.c_str(), nullptr};
  pid_t pid;
  if (posix_spawnp(&pid, fallback[0], nullptr, nullptr, (char *const *)fallback, environ) == 0) reap_later(pid);
  delete req;
  return nullptr;
}
#endif

static void os_notify(const char *title, const char *body, int key, const char *) {
#ifdef __APPLE__
  (void)key;
  const char *argv[] = {"osascript", "-e", "on run argv", "-e",
                        "display notification (item 2 of argv) with title (item 1 of argv)", "-e", "end run",
                        "--", title, body, nullptr};
  pid_t pid;
  if (posix_spawnp(&pid, argv[0], nullptr, nullptr, (char *const *)argv, environ) == 0) reap_later(pid);
#else
  linux_notify_req *req = new linux_notify_req{title, body, key};
  pthread_t th;
  if (pthread_create(&th, nullptr, linux_notify_thread, req) == 0) pthread_detach(th);
  else delete req;
#endif
}

// a window the user closes: the app hears of it, unless it is the last
static void closed_by_user(intnat wid) {
  if (wins.size() > 1 && wins.count(wid)) {
    wins.erase(wid);
    push_closed(wid);
  }
}

#ifdef __APPLE__
template <typename R, typename... A> static R msg(id o, const char *sel, A... a) {
  return ((R(*)(id, SEL, A...))objc_msgSend)(o, sel_registerName(sel), a...);
}
static id cls(const char *n) { return (id)objc_getClass(n); }

static void watch_close(webview_t w, intnat wid) {
#if __has_extension(blocks)
  id win = (id)webview_get_window(w);
  id center = msg<id>(cls("NSNotificationCenter"), "defaultCenter");
  id name = msg<id>(cls("NSString"), "stringWithUTF8String:", "NSWindowWillCloseNotification");
  void (^blk)(id) = ^(id) { closed_by_user(wid); };
  msg<id>(center, "addObserverForName:object:queue:usingBlock:", name, win, (id) nullptr, (id)(void *)blk);
#else
  (void)w;
  (void)wid;
#endif
}
#else
static gboolean on_delete(GtkWidget *, GdkEvent *, gpointer data) {
  closed_by_user((intnat)(intptr_t)data);
  return FALSE;
}
#endif
#endif

// ---------- choosing a folder ----------
//
// The OS's own folder dialog. It is modal, so it is opened from the windows'
// loop after the tick that asked for it, never inside one; what was chosen
// ("" when cancelled) comes back as an event (5) of its own.

#ifdef _WIN32
static std::string utf8(const wchar_t *w) {
  int n = WideCharToMultiByte(CP_UTF8, 0, w, -1, nullptr, 0, nullptr, nullptr);
  std::string s(n > 0 ? n - 1 : 0, '\0');
  if (n > 1) WideCharToMultiByte(CP_UTF8, 0, w, -1, &s[0], n, nullptr, nullptr);
  return s;
}

static void pick_now(pick_req *r) {
  std::string chosen;
  webview_t owner = win_of(r->wid);
  if (!owner) owner = any_win();
  IFileOpenDialog *d = nullptr;
  if (SUCCEEDED(CoCreateInstance(CLSID_FileOpenDialog, nullptr, CLSCTX_INPROC_SERVER, IID_IFileOpenDialog, (void **)&d))) {
    DWORD opts = 0;
    d->GetOptions(&opts);
    d->SetOptions(opts | FOS_PICKFOLDERS | FOS_FORCEFILESYSTEM | FOS_PATHMUSTEXIST);
    d->SetTitle(wide(r->title.c_str()).c_str());
    if (SUCCEEDED(d->Show(owner ? (HWND)webview_get_window(owner) : nullptr))) {
      IShellItem *item = nullptr;
      if (SUCCEEDED(d->GetResult(&item))) {
        PWSTR path = nullptr;
        if (SUCCEEDED(item->GetDisplayName(SIGDN_FILESYSPATH, &path))) {
          chosen = utf8(path);
          CoTaskMemFree(path);
        }
        item->Release();
      }
    }
    d->Release();
  }
  ol_push_event(5, 0, chosen.data(), chosen.size(), r->key);
  delete r;
}

static void pick_folder(pick_req *r) { PostMessageW(msg_hwnd, MSG_PICK, 0, (LPARAM)r); }
#else
#ifdef __APPLE__
// Native macOS NSOpenPanel on the main thread (no osascript subprocess).
static void mac_pick_on_main(void *arg) {
  pick_req *r = (pick_req *)arg;
  std::string out;
  id pool = msg<id>(msg<id>(cls("NSAutoreleasePool"), "alloc"), "init");
  id panel = msg<id>(cls("NSOpenPanel"), "openPanel");
  if (panel) {
    msg<void>(panel, "setCanChooseFiles:", (BOOL)NO);
    msg<void>(panel, "setCanChooseDirectories:", (BOOL)YES);
    msg<void>(panel, "setAllowsMultipleSelection:", (BOOL)NO);
    if (!r->title.empty()) {
      id s = msg<id>(cls("NSString"), "stringWithUTF8String:", r->title.c_str());
      msg<void>(panel, "setMessage:", s);
    }
    long res = msg<long>(panel, "runModal");
    if (res == 1) { // NSModalResponseOK
      id url = msg<id>(panel, "URL");
      if (url) {
        id path = msg<id>(url, "path");
        if (path) {
          const char *utf8 = msg<const char *>(path, "UTF8String");
          if (utf8) out = utf8;
        }
      }
    }
  }
  msg<void>(pool, "drain");
  if (out.size() > 1 && out.back() == '/') out.pop_back();
  ol_push_event(5, 0, out.data(), out.size(), r->key);
  delete r;
}

static void pick_folder(pick_req *r) {
  dispatch_async_f(dispatch_get_main_queue(), r, mac_pick_on_main);
}
#else
// Native Linux GtkFileChooserDialog on the GTK main loop (no zenity/kdialog subprocess).
static void pick_folder(pick_req *r) {
  webview_t w = win_of(r->wid);
  if (!w) w = any_win();
  if (!w) {
    ol_push_event(5, 0, "", 0, r->key);
    delete r;
    return;
  }
  webview_dispatch(w, [](webview_t wv, void *arg) {
    pick_req *req = (pick_req *)arg;
    std::string out;
    GtkWindow *parent = GTK_WINDOW(webview_get_window(wv));
    GtkWidget *dlg = gtk_file_chooser_dialog_new(
        req->title.empty() ? "Select Folder" : req->title.c_str(),
        parent,
        GTK_FILE_CHOOSER_ACTION_SELECT_FOLDER,
        "_Cancel", GTK_RESPONSE_CANCEL,
        "_Open", GTK_RESPONSE_ACCEPT,
        nullptr);
    if (gtk_dialog_run(GTK_DIALOG(dlg)) == GTK_RESPONSE_ACCEPT) {
      char *fn = gtk_file_chooser_get_filename(GTK_FILE_CHOOSER(dlg));
      if (fn) {
        out = fn;
        g_free(fn);
      }
    }
    gtk_widget_destroy(dlg);
    if (out.size() > 1 && out.back() == '/') out.pop_back();
    ol_push_event(5, 0, out.data(), out.size(), req->key);
    delete req;
  }, r);
}
#endif
#endif

#ifdef __APPLE__
// ---------- macOS: the title bar, dragging, the menus ----------

// frameless: the page fills the window to its top edge, under a title bar
// with no title or background; the window's own buttons stay, over the
// page's top left (the page's root has the class ol-mac, oldesk.js)
static void mac_frameless(id win) {
  unsigned long mask = msg<unsigned long>(win, "styleMask");
  msg<void>(win, "setStyleMask:", mask | (1UL << 15)); // NSWindowStyleMaskFullSizeContentView
  msg<void>(win, "setTitlebarAppearsTransparent:", (BOOL)YES);
  msg<void>(win, "setTitleVisibility:", (long)1); // NSWindowTitleHidden
}

static CGRect frame_of(id win) {
#if defined(__x86_64__)
  CGRect r;
  ((void (*)(CGRect *, id, SEL))objc_msgSend_stret)(&r, win, sel_registerName("frame"));
  return r;
#else
  return msg<CGRect>(win, "frame");
#endif
}

// The page's title bar pressed: the window follows the mouse until the
// button is up (the page gets the press, so the window cannot start a drag
// of its own).
static id drag_monitor = nullptr;
static void mac_drag(id win) {
#if __has_extension(blocks)
  if (drag_monitor || !(msg<unsigned long>(cls("NSEvent"), "pressedMouseButtons") & 1)) return;
  CGPoint start = msg<CGPoint>(cls("NSEvent"), "mouseLocation");
  CGPoint origin = frame_of(win).origin;
  id (^handler)(id) = ^id(id e) {
    if (msg<unsigned long>(e, "type") == 2) { // NSEventTypeLeftMouseUp
      if (drag_monitor) msg<void>(cls("NSEvent"), "removeMonitor:", drag_monitor);
      drag_monitor = nullptr;
      return e;
    }
    CGPoint p = msg<CGPoint>(cls("NSEvent"), "mouseLocation");
    msg<void>(win, "setFrameOrigin:", CGPointMake(origin.x + p.x - start.x, origin.y + p.y - start.y));
    return e;
  };
  // left mouse dragged and up
  drag_monitor = msg<id>(cls("NSEvent"), "addLocalMonitorForEventsMatchingMask:handler:", (unsigned long)((1UL << 6) | (1UL << 2)),
                         (id)(void *)handler);
  if (drag_monitor) msg<id>(drag_monitor, "retain");
#else
  (void)win;
#endif
}

// The menus a Mac app has: the app's (hide, quit), Edit (so the shortcuts
// for cut, copy, paste, undo and select all reach the page's text) and
// Window. Quit ends the windows' loop, as closing the last window does: the
// host saves what it keeps before it exits.
static void menu_quit(id, SEL, id) {
  if (webview_t w = any_win()) webview_terminate(w);
}

static id menu_item(id menu, const char *title, const char *action, const char *key, id target = nullptr) {
  id t = msg<id>(cls("NSString"), "stringWithUTF8String:", title);
  id k = msg<id>(cls("NSString"), "stringWithUTF8String:", key);
  id item = msg<id>(msg<id>(cls("NSMenuItem"), "alloc"), "initWithTitle:action:keyEquivalent:", t, sel_registerName(action), k);
  if (target) msg<void>(item, "setTarget:", target);
  msg<void>(menu, "addItem:", item);
  return item;
}

static id submenu(id bar, const char *title) {
  id t = msg<id>(cls("NSString"), "stringWithUTF8String:", title);
  id item = msg<id>(msg<id>(cls("NSMenuItem"), "alloc"), "init");
  id menu = msg<id>(msg<id>(cls("NSMenu"), "alloc"), "initWithTitle:", t);
  msg<void>(item, "setSubmenu:", menu);
  msg<void>(bar, "addItem:", item);
  return menu;
}

// named after the program (a packaged app's name)
static void mac_menus() {
  static bool made = false;
  if (made) return;
  made = true;
  id pname = msg<id>(msg<id>(cls("NSProcessInfo"), "processInfo"), "processName");
  std::string name = msg<const char *>(pname, "UTF8String");
  Class tc = objc_allocateClassPair((Class)cls("NSObject"), "OLMenuTarget", 0);
  class_addMethod(tc, sel_registerName("olQuit:"), (IMP)menu_quit, "v@:@");
  objc_registerClassPair(tc);
  id target = msg<id>(msg<id>((id)tc, "alloc"), "init");
  id bar = msg<id>(msg<id>(cls("NSMenu"), "alloc"), "init");
  id app = submenu(bar, name.c_str());
  menu_item(app, ("Hide " + name).c_str(), "hide:", "h");
  id others = menu_item(app, "Hide Others", "hideOtherApplications:", "h");
  msg<void>(others, "setKeyEquivalentModifierMask:", (unsigned long)((1UL << 20) | (1UL << 19))); // command + option
  menu_item(app, "Show All", "unhideAllApplications:", "");
  msg<void>(app, "addItem:", msg<id>(cls("NSMenuItem"), "separatorItem"));
  menu_item(app, ("Quit " + name).c_str(), "olQuit:", "q", target);
  id edit = submenu(bar, "Edit");
  menu_item(edit, "Undo", "undo:", "z");
  menu_item(edit, "Redo", "redo:", "Z");
  msg<void>(edit, "addItem:", msg<id>(cls("NSMenuItem"), "separatorItem"));
  menu_item(edit, "Cut", "cut:", "x");
  menu_item(edit, "Copy", "copy:", "c");
  menu_item(edit, "Paste", "paste:", "v");
  menu_item(edit, "Select All", "selectAll:", "a");
  id window = submenu(bar, "Window");
  menu_item(window, "Minimize", "performMiniaturize:", "m");
  menu_item(window, "Zoom", "performZoom:", "");
  id nsapp = msg<id>(cls("NSApplication"), "sharedApplication");
  msg<void>(nsapp, "setMainMenu:", bar);
  msg<void>(nsapp, "setWindowsMenu:", window);
}
#endif

// ---------- for OCaml ----------

// a new window, with the app's id for it; one opened while the app runs (a
// window torn off) opens at the mouse. On the main thread; false: it could
// not be made.
static bool create_window(intnat wid, bool debug, const std::string &title, bool mouse) {
#ifdef _WIN32
  ensure_msg_window();
  HWND before = GetForegroundWindow();
#endif
  webview_t w = webview_create(debug, nullptr);
  if (!w) return false;
  wins[wid] = w;
  if (!first_wv) first_wv = w;
  webview_set_title(w, title.c_str());
  webview_set_size(w, mouse ? 1100 : 1280, mouse ? 720 : 800, WEBVIEW_HINT_NONE);
#ifdef _WIN32
  HWND hwnd = (HWND)webview_get_window(w);
  SetWindowSubclass(hwnd, win_proc, 2, (DWORD_PTR)wid);
  if (frameless) SetWindowPos(hwnd, nullptr, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_FRAMECHANGED);
  if (HICON big = icon_of(256)) SendMessageW(hwnd, WM_SETICON, ICON_BIG, (LPARAM)big);
  if (HICON small = icon_of(GetSystemMetrics(SM_CXSMICON))) SendMessageW(hwnd, WM_SETICON, ICON_SMALL, (LPARAM)small);
  // OL_DESKTOP_BACKGROUND (tests): off screen, at the bottom, and the
  // window that had the focus gets it back
  if (getenv("OL_DESKTOP_BACKGROUND")) {
    SetWindowPos(hwnd, HWND_BOTTOM, -3000, 40, 0, 0, SWP_NOSIZE | SWP_NOACTIVATE);
    if (before) SetForegroundWindow(before);
  } else if (mouse) {
    POINT p;
    RECT r;
    GetCursorPos(&p);
    GetWindowRect(hwnd, &r);
    MONITORINFO mi;
    mi.cbSize = sizeof mi;
    GetMonitorInfoW(MonitorFromPoint(p, MONITOR_DEFAULTTONEAREST), &mi);
    int ww = r.right - r.left, wh = r.bottom - r.top;
    int x = p.x - FOLLOW_DX, y = p.y - FOLLOW_DY; // the title bar under the mouse
    if (x + ww > mi.rcWork.right) x = mi.rcWork.right - ww;
    if (y + wh > mi.rcWork.bottom) y = mi.rcWork.bottom - wh;
    if (x < mi.rcWork.left) x = mi.rcWork.left;
    if (y < mi.rcWork.top) y = mi.rcWork.top;
    SetWindowPos(hwnd, nullptr, x, y, 0, 0, SWP_NOSIZE | SWP_NOZORDER);
    if (GetAsyncKeyState(GetSystemMetrics(SM_SWAPBUTTON) ? VK_RBUTTON : VK_LBUTTON) & 0x8000) {
      // still being dragged: it follows the mouse until it is dropped
      follow_hwnd = hwnd;
      SetWindowPos(hwnd, HWND_TOP, p.x - FOLLOW_DX, p.y - FOLLOW_DY, 0, 0, SWP_NOSIZE | SWP_NOACTIVATE);
      SetTimer(msg_hwnd, FOLLOW_TIMER, 10, nullptr);
    } else
      raise_hwnd(hwnd);
  }
#elif defined(__APPLE__)
  watch_close(w, wid);
  mac_menus();
  if (frameless) mac_frameless((id)webview_get_window(w));
  if (!app_icon.empty()) {
    id data = msg<id>(cls("NSData"), "dataWithBytes:length:", (const void *)app_icon.data(), (unsigned long)app_icon.size());
    id img = msg<id>(msg<id>(cls("NSImage"), "alloc"), "initWithData:", data);
    msg<void>(msg<id>(cls("NSApplication"), "sharedApplication"), "setApplicationIconImage:", img);
  }
#else
  GtkWidget *gw = (GtkWidget *)webview_get_window(w);
  if (frameless) gtk_window_set_decorated(GTK_WINDOW(gw), FALSE);
  if (!app_icon.empty()) {
    GdkPixbufLoader *ld = gdk_pixbuf_loader_new();
    if (gdk_pixbuf_loader_write(ld, (const guchar *)app_icon.data(), app_icon.size(), nullptr) &&
        gdk_pixbuf_loader_close(ld, nullptr))
      gtk_window_set_icon(GTK_WINDOW(gw), gdk_pixbuf_loader_get_pixbuf(ld));
    g_object_unref(ld);
  }
  g_signal_connect(G_OBJECT(gw), "delete-event", G_CALLBACK(on_delete), (gpointer)(intptr_t)wid);
  if (mouse) {
    gint x = 0, y = 0;
    GdkSeat *seat = gdk_display_get_default_seat(gdk_display_get_default());
    if (seat) gdk_device_get_position(gdk_seat_get_pointer(seat), nullptr, &x, &y);
    gtk_window_move(GTK_WINDOW(gw), x > 150 ? x - 150 : 0, y > 18 ? y - 18 : 0);
  }
#endif
  return true;
}

extern "C" value ol_wv_create(value vwid, value debug, value title, value at_mouse) {
  CAMLparam4(vwid, debug, title, at_mouse);
  intnat wid = Long_val(vwid);
  bool dbg = Bool_val(debug), mouse = Bool_val(at_mouse), made = true;
  std::string t = String_val(title);
  on_main([&] { made = create_window(wid, dbg, t, mouse); });
  if (!made) caml_failwith("could not create the window (on Windows, the WebView2 runtime is needed)");
  CAMLreturn(Val_unit);
}

// windows without the OS's title bar, from now on
extern "C" value ol_wv_set_frameless(value on) {
  bool f = Bool_val(on);
  later([f] { frameless = f; });
  return Val_unit;
}

// What the page's own title bar asks of its window: "min", "max" (or back),
// "close", or "drag" (move it with the mouse, while its button is down).
static void window_action(intnat wid, const std::string &a) {
  webview_t w = win_of(wid);
  if (!w) return;
#ifdef _WIN32
  HWND h = (HWND)webview_get_window(w);
  if (a == "min") ShowWindow(h, SW_MINIMIZE);
  else if (a == "max") ShowWindow(h, IsZoomed(h) ? SW_RESTORE : SW_MAXIMIZE);
  else if (a == "close") PostMessageW(h, WM_CLOSE, 0, 0);
  else if (a == "drag" && (GetAsyncKeyState(GetSystemMetrics(SM_SWAPBUTTON) ? VK_RBUTTON : VK_LBUTTON) & 0x8000)) {
    ReleaseCapture();
    PostMessageW(h, WM_NCLBUTTONDOWN, HTCAPTION, 0); // the OS moves it (and snaps it)
  }
#elif defined(__APPLE__)
  id win = (id)webview_get_window(w);
  if (a == "min") msg<void>(win, "miniaturize:", (id) nullptr);
  else if (a == "max") msg<void>(win, "zoom:", (id) nullptr);
  else if (a == "close") msg<void>(win, "performClose:", (id) nullptr);
  else if (a == "drag") mac_drag(win);
#else
  GtkWindow *gw = GTK_WINDOW(webview_get_window(w));
  if (a == "min") gtk_window_iconify(gw);
  else if (a == "max") {
    if (gtk_window_is_maximized(gw)) gtk_window_unmaximize(gw);
    else gtk_window_maximize(gw);
  } else if (a == "close") gtk_window_close(gw);
  else if (a == "drag") {
    gint x = 0, y = 0;
    GdkSeat *seat = gdk_display_get_default_seat(gdk_display_get_default());
    if (seat) gdk_device_get_position(gdk_seat_get_pointer(seat), nullptr, &x, &y);
    gtk_window_begin_move_drag(gw, 1, x, y, GDK_CURRENT_TIME);
  }
#endif
}

extern "C" value ol_wv_window(value vwid, value action) {
  intnat wid = Long_val(vwid);
  std::string a = String_val(action);
  later([wid, a] { window_action(wid, a); });
  return Val_unit;
}

// the app's icon (a PNG), for the windows made from now on
extern "C" value ol_wv_set_icon(value png) {
  std::string p(String_val(png), caml_string_length(png));
  later([p] { app_icon = p; });
  return Val_unit;
}

// An executable with the app's icon (Windows): the PNG as its icon resource
// (group 1, the one Explorer shows). Returns whether it worked.
extern "C" value ol_stamp_icon(value exe, value png) {
#ifdef _WIN32
#pragma pack(push, 2)
  struct {
    WORD reserved, type, count;
    BYTE w, h, colors, reserved2;
    WORD planes, bits;
    DWORD bytes;
    WORD id;
  } dir = {0, 1, 1, 0, 0, 0, 0, 1, 32, (DWORD)caml_string_length(png), 1};
#pragma pack(pop)
  HANDLE u = BeginUpdateResourceW(wide(String_val(exe)).c_str(), FALSE);
  if (!u) return Val_false;
  bool ok = UpdateResourceW(u, (LPCWSTR)RT_ICON, MAKEINTRESOURCEW(1), MAKELANGID(LANG_NEUTRAL, SUBLANG_NEUTRAL),
                            (LPVOID)String_val(png), (DWORD)caml_string_length(png)) &&
            UpdateResourceW(u, (LPCWSTR)RT_GROUP_ICON, MAKEINTRESOURCEW(1), MAKELANGID(LANG_NEUTRAL, SUBLANG_NEUTRAL),
                            &dir, sizeof dir);
  return Val_bool(EndUpdateResourceW(u, !ok) && ok);
#else
  (void)exe;
  (void)png;
  return Val_false;
#endif
}

// a window shows a web page (a browser window, not the app's page)
extern "C" value ol_wv_navigate(value vwid, value url) {
  intnat wid = Long_val(vwid);
  std::string u = String_val(url);
  later([wid, u] {
    if (webview_t w = win_of(wid)) webview_navigate(w, u.c_str());
  });
  return Val_unit;
}

// every window closes: the app ends
extern "C" value ol_wv_quit(value unit) {
  later([] {
    if (webview_t w = any_win()) webview_terminate(w);
  });
  return unit;
}

// a web page in the system's browser (the caller checks it is http or https)
// The text on the system's clipboard ("": none), for a paste into a
// terminal: a page's own clipboard API is not allowed everywhere (WKWebView
// refuses it to a page loaded from a string).
// A packaged app is a GUI program on Windows (no console window opens with
// it), so `APP cli ...` run in a console has no standard output of its own:
// it takes its parent's console, when there is one and nothing was
// redirected (output into a pipe or a file is left as it is).
extern "C" value ol_attach_console(value unit) {
#ifdef _WIN32
  HANDLE out = GetStdHandle(STD_OUTPUT_HANDLE);
  if ((out == nullptr || out == INVALID_HANDLE_VALUE) && AttachConsole(ATTACH_PARENT_PROCESS)) {
    FILE *f;
    freopen_s(&f, "CONOUT$", "w", stdout);
    freopen_s(&f, "CONOUT$", "w", stderr);
    freopen_s(&f, "CONIN$", "r", stdin);
    // OCaml's channels write to descriptors 1 and 2
    HANDLE con = CreateFileW(L"CONOUT$", GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, nullptr,
                             OPEN_EXISTING, 0, nullptr);
    if (con != INVALID_HANDLE_VALUE) {
      int fd = _open_osfhandle((intptr_t)con, 0);
      if (fd >= 0) {
        _dup2(fd, 1);
        _dup2(fd, 2);
      }
    }
  } else if (out == nullptr || out == INVALID_HANDLE_VALUE) {
    // Started with no console and nothing redirected (from Explorer, the
    // Start menu or a shortcut): descriptors 1 and 2 are invalid, so the
    // first print would raise and end the app. Send the output to NUL.
    FILE *f;
    freopen_s(&f, "NUL", "w", stdout);
    freopen_s(&f, "NUL", "w", stderr);
    int fd = _open("NUL", _O_WRONLY);
    if (fd >= 0) {
      _dup2(fd, 1);
      _dup2(fd, 2);
      if (fd > 2) _close(fd);
    }
  }
#endif
  return unit;
}

extern "C" value ol_clipboard_text(value unit) {
  CAMLparam1(unit);
  std::string out;
#ifdef _WIN32
  if (OpenClipboard(nullptr)) {
    if (HANDLE h = GetClipboardData(CF_UNICODETEXT)) {
      if (const wchar_t *w = (const wchar_t *)GlobalLock(h)) {
        out = utf8(w);
        GlobalUnlock(h);
      }
    }
    CloseClipboard();
  }
#elif defined(__APPLE__)
  on_main([&] {
    id pb = msg<id>(cls("NSPasteboard"), "generalPasteboard");
    id type = msg<id>(cls("NSString"), "stringWithUTF8String:", "public.utf8-plain-text");
    id s = msg<id>(pb, "stringForType:", type);
    if (s) {
      const char *c = msg<const char *>(s, "UTF8String");
      if (c) out = c;
    }
  });
#else
  if (gchar *t = gtk_clipboard_wait_for_text(gtk_clipboard_get(GDK_SELECTION_CLIPBOARD))) {
    out = t;
    g_free(t);
  }
#endif
  CAMLreturn(caml_copy_string(out.c_str()));
}

extern "C" value ol_open_url(value url) {
#ifdef _WIN32
  ShellExecuteW(nullptr, L"open", wide(String_val(url)).c_str(), nullptr, nullptr, SW_SHOWNORMAL);
#else
#ifdef __APPLE__
  const char *argv[] = {"open", String_val(url), nullptr};
#else
  const char *argv[] = {"xdg-open", String_val(url), nullptr};
#endif
  pid_t pid;
  if (posix_spawnp(&pid, argv[0], nullptr, nullptr, (char *const *)argv, environ) == 0) reap_later(pid);
#endif
  return Val_unit;
}

// A file or folder in the system's file manager: a folder opens, a file's
// folder opens with it selected. The caller checks the path exists.
extern "C" value ol_reveal(value vpath, value vdir) {
  std::string path = String_val(vpath);
  bool dir = Bool_val(vdir);
#ifdef _WIN32
  for (char &c : path)
    if (c == '/') c = '\\';
  std::wstring w = wide(path.c_str());
  if (dir) ShellExecuteW(nullptr, L"open", w.c_str(), nullptr, nullptr, SW_SHOWNORMAL);
  else {
    CoInitializeEx(nullptr, COINIT_APARTMENTTHREADED);
    if (PIDLIST_ABSOLUTE item = ILCreateFromPathW(w.c_str())) {
      SHOpenFolderAndSelectItems(item, 0, nullptr, 0);
      ILFree(item);
    }
  }
#else
#ifdef __APPLE__
  const char *argv[] = {"open", dir ? path.c_str() : "-R", dir ? nullptr : path.c_str(), nullptr};
#else
  std::string folder = path;
  if (!dir) {
    size_t i = folder.find_last_of('/');
    folder = i == std::string::npos ? "." : (i == 0 ? "/" : folder.substr(0, i));
  }
  const char *argv[] = {"xdg-open", folder.c_str(), nullptr};
#endif
  pid_t pid;
  if (posix_spawnp(&pid, argv[0], nullptr, nullptr, (char *const *)argv, environ) == 0) reap_later(pid);
#endif
  return Val_unit;
}

// closed by the app (never the last window: the host keeps that one)
static void close_window(intnat wid) {
  webview_t w = win_of(wid);
  if (!w || wins.size() <= 1) return;
  wins.erase(wid);
#ifdef _WIN32
  ShowWindow((HWND)webview_get_window(w), SW_HIDE);
  PostMessageW(msg_hwnd, MSG_FREE, 0, (LPARAM)w); // freed from the loop, not inside a tick
#elif defined(__APPLE__)
  msg<void>((id)webview_get_window(w), "close");
#else
  gtk_window_close(GTK_WINDOW(webview_get_window(w)));
#endif
}

extern "C" value ol_wv_close(value vwid) {
  intnat wid = Long_val(vwid);
  later([wid] { close_window(wid); });
  return Val_unit;
}

static void raise_window(intnat wid) {
  webview_t w = win_of(wid);
  if (!w) return;
#ifdef _WIN32
  raise_hwnd((HWND)webview_get_window(w));
#elif defined(__APPLE__)
  msg<void>((id)webview_get_window(w), "makeKeyAndOrderFront:", (id) nullptr);
#else
  gtk_window_present(GTK_WINDOW(webview_get_window(w)));
#endif
}

extern "C" value ol_wv_raise(value vwid) {
  intnat wid = Long_val(vwid);
  later([wid] { raise_window(wid); });
  return Val_unit;
}

extern "C" value ol_wv_pick_folder(value vwid, value key, value title) {
  pick_folder(new pick_req{Long_val(vwid), Int_val(key), String_val(title)});
  return Val_unit;
}

extern "C" value ol_wv_set_html(value vwid, value html) {
  intnat wid = Long_val(vwid);
  std::string h = String_val(html);
  later([wid, h] {
    if (webview_t w = win_of(wid)) webview_set_html(w, h.c_str());
  });
  return Val_unit;
}

extern "C" value ol_wv_eval(value vwid, value js) {
  intnat wid = Long_val(vwid);
  std::string s = String_val(js);
  later([wid, s] {
    if (webview_t w = win_of(wid)) webview_eval(w, s.c_str());
  });
  return Val_unit;
}

extern "C" value ol_wv_bind(value vwid, value name) {
  intnat wid = Long_val(vwid);
  std::string n = String_val(name);
  later([wid, n] {
    if (webview_t w = win_of(wid)) webview_bind(w, n.c_str(), on_call, new bind_ctx{wid, n});
  });
  return Val_unit;
}

extern "C" value ol_wv_return(value vwid, value id, value status, value result) {
  intnat wid = Long_val(vwid);
  int st = Int_val(status);
  std::string i = String_val(id), r = String_val(result);
  later([wid, i, st, r] {
    if (webview_t w = win_of(wid)) webview_return(w, i.c_str(), st, r.c_str());
  });
  return Val_unit;
}

extern "C" value ol_wv_set_title(value vwid, value title) {
  intnat wid = Long_val(vwid);
  std::string t = String_val(title);
  later([wid, t] {
    if (webview_t w = win_of(wid)) webview_set_title(w, t.c_str());
  });
  return Val_unit;
}

extern "C" value ol_wv_notify(value title, value body, value key, value app) {
  std::string t = String_val(title), b = String_val(body), a = String_val(app);
  int k = Int_val(key);
  later([t, b, k, a] { os_notify(t.c_str(), b.c_str(), k, a.c_str()); });
  return Val_unit;
}

#ifdef __APPLE__
// The main thread, from the start (ol_desktop.ml, once OCaml's thread is
// started): the windows' jobs and loop. It never runs OCaml again; when the
// loop ends, OCaml's thread saves what it keeps and ends the process.
extern "C" value ol_wv_host(value unit) {
  caml_enter_blocking_section();
  // Before the loop, jobs as they come, run here rather than from the main
  // queue: the first window's web view runs a loop of its own while it
  // starts, which must not be nested in a main-queue block.
  pthread_mutex_lock(&hl);
  for (;;) {
    if (!jobs.empty()) {
      pthread_mutex_unlock(&hl);
      drain_jobs();
      pthread_mutex_lock(&hl);
    } else if (run_asked)
      break;
    else
      pthread_cond_wait(&to_main, &hl);
  }
  // from here jobs reach the main thread through the main queue
  looping = true;
  pthread_mutex_unlock(&hl);
  if (first_wv) webview_run(first_wv);
  pthread_mutex_lock(&hl);
  looping = false;
  loop_ended = true;
  pthread_mutex_unlock(&hl);
  drain_jobs(); // those asked before the loop ended
  for (auto &kv : wins) webview_destroy(kv.second);
  wins.clear();
  pthread_mutex_lock(&hl);
  host_done = true;
  pthread_cond_broadcast(&to_app);
  pthread_mutex_unlock(&hl);
  for (;;) pause();
  return unit;
}

// OCaml's thread: the pages' calls and the wakes, in order, until the
// windows are gone
extern "C" value ol_wv_run(value unit) {
  CAMLparam1(unit);
  pthread_mutex_lock(&hl);
  run_asked = true;
  pthread_cond_signal(&to_main);
  pthread_mutex_unlock(&hl);
  // what processes printed before there was a window to wake (see below)
  ol_wake();
  caml_enter_blocking_section();
  pthread_mutex_lock(&hl);
  while (!host_done) {
    if (evs.empty()) {
      pthread_cond_wait(&to_app, &hl);
      continue;
    }
    host_ev e = std::move(evs.front());
    evs.pop_front();
    if (!e.call) wake_queued = false;
    pthread_mutex_unlock(&hl);
    caml_leave_blocking_section();
    if (e.call) call_ocaml(e.name, e.sid, e.req);
    else wake_ocaml();
    caml_enter_blocking_section();
    pthread_mutex_lock(&hl);
  }
  pthread_mutex_unlock(&hl);
  caml_leave_blocking_section();
  CAMLreturn(Val_unit);
}
#else
// OCaml stays on the main thread here (see ol_wv_run)
extern "C" value ol_wv_host(value unit) { return unit; }

// until the last window closes
extern "C" value ol_wv_run(value unit) {
  CAMLparam1(unit);
  // what processes printed before there was a window to wake: a wake that
  // found none was dropped, and the queue sends no other until it is polled
  ol_wake();
  blocking = true;
  caml_enter_blocking_section();
#ifdef _WIN32
  // the thread's loop, serving every window (webview_run's own, without
  // tying it to one window, which may close first)
  MSG m;
  while (GetMessageW(&m, nullptr, 0, 0) > 0) {
    TranslateMessage(&m);
    DispatchMessageW(&m);
  }
#else
  if (first_wv) webview_run(first_wv);
#endif
  blocking = false;
  caml_leave_blocking_section();
  for (auto &kv : wins) webview_destroy(kv.second);
  wins.clear();
  CAMLreturn(Val_unit);
}
#endif

// the event queue wakes the windows' loop (pty_stubs.c)
static int wake_registered = (ol_set_wake(ol_wake), 0);
