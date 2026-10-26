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
#include <netinet/in.h>
#include <pthread.h>
#include <sys/socket.h>
#include <unistd.h>
typedef int sock_t;
#define BAD_SOCK (-1)
#define close_sock close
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

/* one connection: its request line, as an event */
static void serve(sock_t c) {
  char *buf = malloc(MAX_LINE);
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
#ifdef _WIN32
  WSADATA w;
  WSAStartup(MAKEWORD(2, 2), &w);
  InitializeCriticalSection(&lk);
#endif
  srv = socket(AF_INET, SOCK_STREAM, 0);
  if (srv == BAD_SOCK) caml_failwith("socket");
  struct sockaddr_in a;
  memset(&a, 0, sizeof a);
  a.sin_family = AF_INET;
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  a.sin_port = 0;
  if (bind(srv, (struct sockaddr *)&a, sizeof a) != 0 || listen(srv, 8) != 0) caml_failwith("bind");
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
  int id = Int_val(vid);
  if (id < 0 || id >= MAX_CONNS) return Val_unit;
  lock();
  sock_t c = conn_used[id] ? conns[id] : BAD_SOCK;
  conn_used[id] = 0;
  unlock();
  if (c == BAD_SOCK) return Val_unit;
  const char *p = String_val(text);
  size_t left = caml_string_length(text);
  while (left > 0) {
    int n = send(c, p, (int)(left > 65536 ? 65536 : left), 0);
    if (n <= 0) break;
    p += n;
    left -= (size_t)n;
  }
  close_sock(c);
  return Val_unit;
}
