// Hand-written C version of bench/app.ol: same state, same HTML, same add.
// usage: bench N   -> prints GET/POST timings and a hash of the GET body
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { long id; char *title; int done; } todo;
typedef struct { todo *items; size_t len, cap; } store;
typedef struct { char *buf; size_t len, cap; } sbuf;

static void sb_put(sbuf *b, const char *s, size_t n) {
  if (b->len + n + 1 > b->cap) {
    while (b->len + n + 1 > b->cap) b->cap = b->cap ? b->cap * 2 : 256;
    b->buf = realloc(b->buf, b->cap);
  }
  memcpy(b->buf + b->len, s, n);
  b->len += n;
  b->buf[b->len] = 0;
}
static void sb_str(sbuf *b, const char *s) { sb_put(b, s, strlen(s)); }

static void sb_escape(sbuf *b, const char *s) {
  for (; *s; s++) {
    switch (*s) {
      case '<': sb_str(b, "&lt;"); break;
      case '>': sb_str(b, "&gt;"); break;
      case '&': sb_str(b, "&amp;"); break;
      case '"': sb_str(b, "&quot;"); break;
      case '\'': sb_str(b, "&#39;"); break;
      default: sb_put(b, s, 1);
    }
  }
}

// Todos are kept sorted by id (ids only grow), matching collect's order.
static void render(const store *st, sbuf *out) {
  char num[32];
  out->len = 0;
  sb_str(out, "<ul>");
  for (size_t i = 0; i < st->len; i++) {
    const todo *t = &st->items[i];
    sb_str(out, "<li id=\"t");
    snprintf(num, sizeof num, "%ld", t->id);
    sb_str(out, num);
    sb_str(out, t->done ? "\" class=\"done\">" : "\" class=\"open\">");
    sb_escape(out, t->title);
    sb_str(out, "</li>");
  }
  sb_str(out, "</ul>");
}

static void add(store *st, long id, const char *title) {
  if (st->len == st->cap) {
    st->cap = st->cap ? st->cap * 2 : 16;
    st->items = realloc(st->items, st->cap * sizeof(todo));
  }
  st->items[st->len++] = (todo){id, strdup(title), 0};
}

static double now_s(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static uint64_t fnv(const char *s, size_t n) {
  uint64_t h = 14695981039346656037ULL;
  for (size_t i = 0; i < n; i++) { h ^= (unsigned char)s[i]; h *= 1099511628211ULL; }
  return h;
}

static int cmp_double(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return (x > y) - (x < y);
}

static store st;
static sbuf out;
static volatile size_t sink;

static void op_get(void) { render(&st, &out); sink += out.len; }
static void op_post(void) {
  add(&st, 1000000000L, "New item");
  sink += st.len;
  free(st.items[--st.len].title); // undo, so every sample starts from the same state
}

// Median and min time per operation, over 11 samples of an adaptive batch.
static void measure(const char *name, long n, void (*op)(void)) {
  long reps = 1;
  for (;;) {
    double t0 = now_s();
    for (long r = 0; r < reps; r++) op();
    if (now_s() - t0 > 0.002 || reps > (1L << 30)) break;
    reps *= 2;
  }
  double s[11];
  for (int k = 0; k < 11; k++) {
    double t0 = now_s();
    for (long r = 0; r < reps; r++) op();
    s[k] = (now_s() - t0) / reps;
  }
  qsort(s, 11, sizeof(double), cmp_double);
  printf("c %s N=%ld median_us=%.3f min_us=%.3f\n", name, n, s[5] * 1e6, s[0] * 1e6);
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 100;
  char title[128];
  for (long i = 1; i <= n; i++) {
    snprintf(title, sizeof title, "Task %ld <x> & \"q\"", i);
    add(&st, i, title);
    st.items[st.len - 1].done = (i % 3 == 0);
  }
  render(&st, &out);
  printf("c hash N=%ld bytes=%zu fnv=%016llx\n", n, out.len, (unsigned long long)fnv(out.buf, out.len));
  measure("GET", n, op_get);
  measure("POST", n, op_post);
  return 0;
}
