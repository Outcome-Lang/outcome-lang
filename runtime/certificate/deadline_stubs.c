/* The timer behind deadline.ml. Each start makes one detached thread that
   sleeps and then, if no stop or later start came since, writes its message
   and ends the process. It touches nothing of OCaml's. */
#define CAML_NAME_SPACE
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <caml/mlvalues.h>
#ifdef _WIN32
#include <windows.h>
#else
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <time.h>
#include <unistd.h>
#endif

typedef struct { long generation; intnat ms; size_t length; char text[1]; } deadline_t;

#ifdef _WIN32
static volatile LONG current = 0;
#define NEXT() InterlockedIncrement(&current)
#define CURRENT() InterlockedCompareExchange(&current, 0, 0)

static DWORD WINAPI keep(LPVOID arg)
{
  deadline_t *d = arg;
  DWORD n;
  Sleep((DWORD) d->ms);
  if (d->generation == CURRENT()) {
    WriteFile(GetStdHandle(STD_ERROR_HANDLE), d->text, (DWORD) d->length, &n, NULL);
    TerminateProcess(GetCurrentProcess(), 1);
  }
  free(d);
  return 0;
}
#else
static long current = 0;
#define NEXT() __atomic_add_fetch(&current, 1, __ATOMIC_ACQ_REL)
#define CURRENT() __atomic_load_n(&current, __ATOMIC_ACQUIRE)

static void *keep(void *arg)
{
  deadline_t *d = arg;
  struct timespec left = { d->ms / 1000, (d->ms % 1000) * 1000000L };
  while (nanosleep(&left, &left) != 0 && errno == EINTR) { }
  if (d->generation == CURRENT()) {
    size_t at = 0;
    while (at < d->length) {
      ssize_t n = write(2, d->text + at, d->length - at);
      if (n > 0) at += (size_t) n;
      else if (errno != EINTR) break;
    }
    _exit(1);
  }
  free(d);
  return NULL;
}
#endif

/* milliseconds -> message -> started */
CAMLprim value ol_deadline_start(value ms, value text)
{
  size_t n = caml_string_length(text);
  deadline_t *d = malloc(sizeof(deadline_t) + n + 1);
  int ok = 0;
  if (d == NULL) return Val_false;
  d->ms = Long_val(ms);
  memcpy(d->text, String_val(text), n);
  d->text[n] = '\n';
  d->length = n + 1;
  d->generation = NEXT();
#ifdef _WIN32
  HANDLE t = CreateThread(NULL, 0, keep, d, 0, NULL);
  if (t != NULL) { CloseHandle(t); ok = 1; }
#else
  pthread_t t;
  pthread_attr_t a;
  sigset_t all, old;
  /* the program's signals are its own threads' */
  sigfillset(&all);
  pthread_sigmask(SIG_SETMASK, &all, &old);
  if (pthread_attr_init(&a) == 0) {
    ok = pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED) == 0 && pthread_create(&t, &a, keep, d) == 0;
    pthread_attr_destroy(&a);
  }
  pthread_sigmask(SIG_SETMASK, &old, NULL);
#endif
  if (!ok) free(d);
  return Val_bool(ok);
}

CAMLprim value ol_deadline_stop(value unit)
{
  NEXT();
  return Val_unit;
}
