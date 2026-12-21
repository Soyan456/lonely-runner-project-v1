/*
 * lonely.c — exact first lonely times for "How long can the lonely runner wait?"
 *
 * Build:   gcc -O2 -o lonely lonely.c        (needs a compiler with __int128: gcc or clang)
 *
 * Usage:
 *   ./lonely set n v1 v2 ...      first lonely time of the speeds v1..vk with n runners
 *                                 example: ./lonely set 7 1 3 4 5 7 18      -> 19/42
 *   ./lonely onechange n cap      best single change of the standard set (1..n-1),
 *                                 added speed at most cap
 *   ./lonely table N > file.csv   CSV of the paper's numbers for n = 3..N (see README)
 *
 * Arithmetic is exact: every time is a fraction a/b of 128-bit integers, reduced by gcd.
 * Speed v is lonely at t when n * ||t v|| >= 1, i.e. when the remainder r = (a v) mod b
 * satisfies n*min(r, b-r) >= b.  Equality (distance exactly 1/n) counts as lonely.
 *
 * First lonely time (jump method, Proposition A.5 of the paper): start at t = 0. While some
 * speed v is not lonely at t, t lies in the open window ((m-1/n)/v, (m+1/n)/v) around the
 * integer m nearest to t v; move t to the right end (n m + 1)/(n v), the first time >= t at
 * which v is lonely. No lonely time is skipped, t strictly increases through a finite set,
 * and if t passes 1/2 there is no lonely time at all (lonely times are symmetric about 1/2).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef struct { i128 a, b; } frac;   /* a/b with b > 0 */

static i128 gcd128(i128 x, i128 y) { if (x < 0) x = -x; if (y < 0) y = -y;
  while (y) { i128 t = x % y; x = y; y = t; } return x; }
static frac mk(i128 a, i128 b) { i128 g = gcd128(a, b); if (g == 0) g = 1;
  if (b < 0) { a = -a; b = -b; } frac f = { a / g, b / g }; return f; }
static int cmp(frac x, frac y) { i128 l = x.a * y.b, r = y.a * x.b; return (l > r) - (l < r); }
static double dbl(frac x) { return (double)x.a / (double)x.b; }
static void prt(FILE *o, frac x) { fprintf(o, "%lld/%lld", (long long)x.a, (long long)x.b); }

/* is speed v lonely at t = a/b ? */
static int lonely(i128 a, i128 b, i128 v, int n) {
  i128 r = (a * v) % b; i128 d = r < b - r ? r : b - r;
  return n * d >= b;
}

/* exact first lonely time of V[0..k); returns 0 (and leaves *T) if there is none */
static int first_lonely(const long long *V, int k, int n, frac *T) {
  i128 a = 0, b = 1;
  for (;;) {
    int culprit = -1;
    for (int i = 0; i < k; i++) if (!lonely(a, b, V[i], n)) { culprit = i; break; }
    if (culprit < 0) { *T = mk(a, b); return 1; }
    i128 v = V[culprit];
    i128 x = a * v;                       /* t v = x / b */
    i128 m = (2 * x + b) / (2 * b);       /* nearest integer to x/b (x >= 0) */
    a = (i128)n * m + 1; b = (i128)n * v; /* right end of the window around m */
    i128 g = gcd128(a, b); a /= g; b /= g;
    if (2 * a > b) return 0;              /* past 1/2: no lonely time */
  }
}

/* F(n) from the paper */
static frac F_of(int n) {
  i128 N = n;
  if (n % 2) return mk(N * N - N + 2, 2 * N * N);                       /* 1/2-(n-2)/(2n^2) */
  /* 1/2 - (n^2/2 - n - 1)/(n^2 (n-1)) = (n^2(n-1) - n^2 + 2n + 2) / (2 n^2 (n-1)) */
  return mk(N * N * (N - 1) - N * N + 2 * N + 2, 2 * N * N * (N - 1));
}

/* the extremal one-change set S' ∪ {w}: S' = {1,3,4,...,n-1}, w = n (odd) or n(n-1) (even) */
static int extremal_set(int n, long long *V, long long *w) {
  int k = 0;
  for (int i = 1; i <= n - 1; i++) if (i != 2) V[k++] = i;
  *w = (n % 2) ? n : (long long)n * (n - 1);
  V[k++] = *w;
  return k;
}

/* best single change: remove one speed of 1..n-1, add a speed in (n-1, cap] */
static void best_one_change(int n, long long cap, int *rm, long long *add, frac *best) {
  long long V[256]; best->a = 0; best->b = 1; *rm = 0; *add = 0;
  for (int i = 1; i <= n - 1; i++)
    for (long long a = n; a <= cap; a++) {
      int k = 0;
      for (int x = 1; x <= n - 1; x++) if (x != i) V[k++] = x;
      V[k++] = a;
      frac T;
      if (first_lonely(V, k, n, &T) && cmp(T, *best) > 0) { *best = T; *rm = i; *add = a; }
    }
}

/* slowest sets found by the searches for n = 6..9 (they beat F(n)) */
static const long long REC6[] = {1, 5, 6, 7, 8};
static const long long REC7[] = {1, 3, 4, 5, 7, 18};
static const long long REC8[] = {1, 5, 6, 7, 8, 11, 13};
static const long long REC9[] = {1, 5, 6, 7, 8, 11, 13, 54};

static void table(int N) {
  printf("n,moving_speeds_k,parity,F_exact,F_decimal,half_minus_1_over_2n,"
         "extremal_added_speed,extremal_set,T_extremal_exact,T_extremal_equals_F,"
         "best_one_change_search_cap,best_one_change,best_one_change_T,best_one_change_equals_F,"
         "slowest_known_set,slowest_known_T,slowest_known_T_decimal,slowest_known_changes,status\n");
  for (int n = 3; n <= N; n++) {
    long long V[256], w; int k = extremal_set(n, V, &w);
    frac F = F_of(n), T;
    int ok = first_lonely(V, k, n, &T);
    long long cap = 4LL * n * (n - 1);
    int rm; long long add; frac B;
    best_one_change(n, cap, &rm, &add, &B);

    printf("%d,%d,%s,", n, n - 1, n % 2 ? "odd" : "even");
    prt(stdout, F); printf(",%.10f,%.10f,%lld,\"S' u {%lld}\",", dbl(F), 0.5 - 1.0 / (2.0 * n), w, w);
    if (ok) prt(stdout, T); else printf("none");
    printf(",%s,%lld,\"replace %d by %lld\",", ok && cmp(T, F) == 0 ? "yes" : "NO", cap, rm, add);
    prt(stdout, B); printf(",%s,", cmp(B, F) == 0 ? "yes" : "NO");

    /* slowest known set */
    const long long *R = NULL; int rk = 0, changes = 1; const char *status;
    if (n == 6) { R = REC6; rk = 5; changes = 3; }
    if (n == 7) { R = REC7; rk = 6; changes = 2; }
    if (n == 8) { R = REC8; rk = 7; changes = 3; }
    if (n == 9) { R = REC9; rk = 8; changes = 3; }
    frac S;
    if (R) {
      first_lonely(R, rk, n, &S);
      printf("\"(");
      for (int i = 0; i < rk; i++) printf(i ? " %lld" : "%lld", R[i]);
      printf(")\",");
      status = "beats F(n); found by search (not proved slowest)";
    } else {
      S = T;
      printf("\"S' u {%lld}\",", w);
      if (n <= 5) status = "F(n); best found by search";
      else if (n <= 30) status = "F(n); proved: no set within 3 changes beats it";
      else if (n <= 57) status = "F(n); proved: no set within 2 changes beats it";
      else status = "F(n); proved lower bound tau(n) >= F(n)";
    }
    prt(stdout, S); printf(",%.10f,%d,%s\n", dbl(S), changes, status);
    fflush(stdout);
  }
}

int main(int argc, char **argv) {
  if (argc >= 4 && !strcmp(argv[1], "set")) {
    int n = atoi(argv[2]); long long V[256]; int k = 0;
    for (int i = 3; i < argc && k < 256; i++) V[k++] = atoll(argv[i]);
    if (k != n - 1) fprintf(stderr, "note: %d speeds given; n-1 = %d\n", k, n - 1);
    frac T;
    if (first_lonely(V, k, n, &T)) { prt(stdout, T); printf("  (%.10f)\n", dbl(T)); }
    else printf("no lonely time\n");
    return 0;
  }
  if (argc == 4 && !strcmp(argv[1], "onechange")) {
    int n = atoi(argv[2]); long long cap = atoll(argv[3]); int rm; long long add; frac B;
    best_one_change(n, cap, &rm, &add, &B);
    printf("replace %d by %lld: ", rm, add); prt(stdout, B); printf("  (%.10f)   F(n) = ", dbl(B));
    prt(stdout, F_of(n)); printf("\n");
    return 0;
  }
  if (argc == 3 && !strcmp(argv[1], "table")) { table(atoi(argv[2])); return 0; }
  fprintf(stderr, "usage:\n  %s set n v1 v2 ...\n  %s onechange n cap\n  %s table N > out.csv\n",
          argv[0], argv[0], argv[0]);
  return 1;
}
