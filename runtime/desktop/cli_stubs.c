/* The app's command line: `APP cli WORDS...` talks to the running app over
   a TCP connection to 127.0.0.1 (the port and a secret token are in the
   app's data directory, readable by its user only). A thread accepts
   connections and reads one request line from each; the line becomes an
   event (7) of its own, with the connection's number; the host answers with
   ol_cli_reply, which writes the answer and closes the connection. */

#define _GNU_SOURCE
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
typedef SOCKET sock_t;
#define BAD_SOCK INVALID_SOCKET
#define close_sock closesocket
#else
#include <arpa/inet.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <pthread.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>
typedef int sock_t;
#define BAD_SOCK (-1)
#define close_sock close
#endif
#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0 /* macOS: SO_NOSIGPIPE, set on each connection */
#endif
#include <stdlib.h>
#include <string.h>

#include <caml/alloc.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>

void ol_push_event(int kind, int h, const char *data, size_t len, int code);

enum { EV_CLI = 7, MAX_CONNS = 64, MAX_LINE = 1 << 20 };

static sock_t srv = BAD_SOCK;
static sock_t conns[MAX_CONNS];
static int conn_used[MAX_CONNS];

#ifdef _WIN32
static CRITICAL_SECTION lk;
static void lock(void) { EnterCriticalSection(&lk); }
static void unlock(void) { LeaveCriticalSection(&lk); }
#else
static pthread_mutex_t lk = PTHREAD_MUTEX_INITIALIZER;
static void lock(void) { pthread_mutex_lock(&lk); }
static void unlock(void) { pthread_mutex_unlock(&lk); }
#endif

/* A socket of the command line goes to no child: a process started while a
   request waits for its answer (a terminal the request opens) would hold the
   connection open, and the client would wait for that process to end. */
static void no_inherit(sock_t s) {
#ifdef _WIN32
  SetHandleInformation((HANDLE)s, HANDLE_FLAG_INHERIT, 0);
#else
  fcntl(s, F_SETFD, fcntl(s, F_GETFD) | FD_CLOEXEC);
#endif
}

/* a connection: a client that sends no line holds the command line up for
   at most 10 s; one that has gone away does not end the host (SIGPIPE) */
static void conn_opts(sock_t c) {
  no_inherit(c);
#ifdef _WIN32
  DWORD ms = 10000;
  setsockopt(c, SOL_SOCKET, SO_RCVTIMEO, (const char *)&ms, sizeof ms);
#else
  struct timeval tv = { 10, 0 };
  setsockopt(c, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
#ifdef SO_NOSIGPIPE
  int one = 1;
  setsockopt(c, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
#endif
}

/* one connection: its request line, as an event */
static void serve(sock_t c) {
  conn_opts(c);
  char *buf = malloc(MAX_LINE);
  if (!buf) { close_sock(c); return; }
  size_t len = 0;
  int got_line = 0;
  while (len < MAX_LINE - 1) {
    int n = recv(c, buf + len, (int)(MAX_LINE - 1 - len), 0);
    if (n <= 0) break;
    len += (size_t)n;
    if (memchr(buf, '\n', len)) { got_line = 1; break; }
  }
  if (!got_line) { close_sock(c); free(buf); return; }
  char *nl = memchr(buf, '\n', len);
  len = (size_t)(nl - buf);
  if (len && buf[len - 1] == '\r') len--;
  int id = -1;
  lock();
  for (int i = 0; i < MAX_CONNS; i++)
    if (!conn_used[i]) { conn_used[i] = 1; conns[i] = c; id = i; break; }
  unlock();
  if (id < 0) close_sock(c);
  else ol_push_event(EV_CLI, id, buf, len, 0);
  free(buf);
}

#ifdef _WIN32
static DWORD WINAPI acceptor(LPVOID p) {
  (void)p;
  for (;;) {
    sock_t c = accept(srv, NULL, NULL);
    if (c == BAD_SOCK) break;
    serve(c);
  }
  return 0;
}
#else
static void *acceptor(void *p) {
  (void)p;
  for (;;) {
    sock_t c = accept(srv, NULL, NULL);
    if (c == BAD_SOCK) break;
    serve(c);
  }
  return NULL;
}
#endif

/* listens on 127.0.0.1, a port the OS picks; returns it */
value ol_cli_start(value unit) {
  CAMLparam1(unit);
  if (srv != BAD_SOCK) caml_failwith("the command line is already listening");
#ifdef _WIN32
  static int ready = 0;
  if (!ready) {
    WSADATA w;
    WSAStartup(MAKEWORD(2, 2), &w);
    InitializeCriticalSection(&lk);
    ready = 1;
  }
#endif
  srv = socket(AF_INET, SOCK_STREAM, 0);
  if (srv == BAD_SOCK) caml_failwith("socket");
  no_inherit(srv);
  struct sockaddr_in a;
  memset(&a, 0, sizeof a);
  a.sin_family = AF_INET;
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  a.sin_port = 0;
  if (bind(srv, (struct sockaddr *)&a, sizeof a) != 0 || listen(srv, 8) != 0) {
    close_sock(srv);
    srv = BAD_SOCK;
    caml_failwith("bind");
  }
  socklen_t al = sizeof a;
  getsockname(srv, (struct sockaddr *)&a, &al);
#ifdef _WIN32
  CloseHandle(CreateThread(NULL, 0, acceptor, NULL, 0, NULL));
#else
  pthread_t th;
  pthread_create(&th, NULL, acceptor, NULL);
  pthread_detach(th);
#endif
  CAMLreturn(Val_int(ntohs(a.sin_port)));
}

/* the answer to a connection's request; then it closes */
value ol_cli_reply(value vid, value text) {
  intnat lid = Long_val(vid); /* an int of OCaml: no narrowing before the range check */
  int id = lid >= 0 && lid < MAX_CONNS ? (int)lid : -1;
  if (id < 0 || id >= MAX_CONNS) return Val_unit;
  lock();
  sock_t c = conn_used[id] ? conns[id] : BAD_SOCK;
  conn_used[id] = 0;
  unlock();
  if (c == BAD_SOCK) return Val_unit;
  const char *p = String_val(text);
  size_t left = caml_string_length(text);
  while (left > 0) {
    int n = send(c, p, (int)(left > 65536 ? 65536 : left), MSG_NOSIGNAL);
    if (n <= 0) break;
    p += n;
    left -= (size_t)n;
  }
  close_sock(c);
  return Val_unit;
}
