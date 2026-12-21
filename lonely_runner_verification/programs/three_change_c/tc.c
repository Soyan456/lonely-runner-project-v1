/* tc.c -- exact search for k-change speed sets (k = 2 or 3 changes) that beat F(n)
 * for the Lonely Runner problem.  All arithmetic is exact rational (int64 num/den,
 * int128 cross products, overflow asserted).
 *
 * usage: tc n changes worker nworkers [ell]
 *   optional 5th arg: use the weaker a-bound dd/(ell(n-dd)) instead of dd/(L0(n-dd)), L0 = longest piece of LC
 *   changes = 2 : R = {2, j},      add a < b
 *   changes = 3 : R = {2, j1, j2}, add a < b < c
 * R index (in lexicographic enumeration order) is split by idx % nworkers == worker.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef __int128 i128;
typedef int64_t i64;
typedef struct { i64 p, q; } Q;          /* p/q, q > 0 */
typedef struct { Q lo, hi; } Piece;      /* closed [lo,hi], lo <= hi */

static int n, K;
static Q Fval;

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "ASSERT FAILED %s line %d\n", #c, __LINE__); exit(3);} } while (0)
static const i64 LIM = (i64)1 << 61;

static Q mk(i128 p, i128 q) {
    CHECK(q > 0);
    i128 a = p < 0 ? -p : p, b = q;
    while (b) { i128 t = a % b; a = b; b = t; }
    if (a > 1) { p /= a; q /= a; }
    CHECK(q < LIM && p < LIM && p > -LIM);
    Q r = { (i64)p, (i64)q }; return r;
}
static int cmpq(Q a, Q b) { i128 l = (i128)a.p * b.q, r = (i128)b.p * a.q; return (l > r) - (l < r); }
static i128 floordiv(i128 a, i128 b) { /* b > 0 */ i128 d = a / b; if ((a % b != 0) && (a < 0)) d--; return d; }

/* lonely test: ||t v|| >= 1/n */
static int lonely(Q t, i64 v) {
    i128 x = ((i128)v * t.p) % t.q; if (x < 0) x += t.q;
    i128 d = x < t.q - x ? x : t.q - x;
    return (i128)n * d >= t.q;
}

/* ---- piece lists ---- */
typedef struct { Piece *a; int len, cap; } PL;
static void pl_push(PL *L, Q lo, Q hi) {
    if (L->len == L->cap) { L->cap = L->cap ? 2 * L->cap : 64; L->a = realloc(L->a, sizeof(Piece) * L->cap); CHECK(L->a); }
    L->a[L->len].lo = lo; L->a[L->len].hi = hi; L->len++;
}

/* keep the part of pieces where speed v is lonely (remove open windows ((nm-1)/(nv),(nm+1)/(nv))) */
static void sub_speed(const PL *in, i64 v, PL *out) {
    out->len = 0;
    i128 nv = (i128)n * v; CHECK(nv < LIM);
    for (int i = 0; i < in->len; i++) {
        Q lo = in->a[i].lo, hi = in->a[i].hi;
        i128 m0 = floordiv((i128)v * lo.p, lo.q) - 1, m1 = floordiv((i128)v * hi.p, hi.q) + 1;
        for (i128 m = m0; m <= m1; m++) {
            Q A = mk((i128)n * m + 1, nv), B = mk((i128)n * m + n - 1, nv);
            Q L = cmpq(lo, A) >= 0 ? lo : A, H = cmpq(hi, B) <= 0 ? hi : B;
            if (cmpq(L, H) <= 0) pl_push(out, L, H);
        }
    }
}
/* longest piece length as a fraction num/den (int128) ; returns index */
static int longest(const PL *L, i128 *num, i128 *den) {
    int best = -1; i128 bn = -1, bd = 1;
    for (int i = 0; i < L->len; i++) {
        Q lo = L->a[i].lo, hi = L->a[i].hi;
        i128 nn = (i128)hi.p * lo.q - (i128)lo.p * hi.q, dd = (i128)hi.q * lo.q;
        if (best < 0 || nn * bd > bn * dd) { best = i; bn = nn; bd = dd; }
    }
    *num = bn; *den = bd; return best;
}
/* does speed c make every piece of L non-lonely (inside an open window)? piece 'first' checked first */
static int covers(const PL *L, i64 c, int first) {
    for (int ii = -1; ii < L->len; ii++) {
        int i = ii < 0 ? first : ii; if (ii == first) continue;
        Q p = L->a[i].lo, q = L->a[i].hi;
        /* smallest integer m with m > c q - 1/n : m = floor((n c q.p - q.q)/(n q.q)) + 1 */
        i128 m = floordiv((i128)n * c * q.p - q.q, (i128)n * q.q) + 1;
        /* need m < c p + 1/n  <=>  n(c p.p - m p.q) + p.q > 0 */
        if (!((i128)n * ((i128)c * p.p - m * p.q) + p.q > 0)) return 0;
    }
    return 1;
}
/* exact first lonely time by jumping */
static Q jumpT(const i64 *V, int nv) {
    Q t = { 0, 1 };
    for (long it = 0;; it++) {
        int bad = -1;
        for (int i = 0; i < nv; i++) if (!lonely(t, V[i])) { bad = i; break; }
        if (bad < 0) return t;
        i64 v = V[bad];
        i128 tv_num = (i128)v * t.p; i128 fl = floordiv(tv_num, t.q);
        i128 fr_num = tv_num - fl * t.q; /* frac = fr_num / t.q */
        i128 m = ((i128)n * fr_num < t.q) ? fl : fl + 1;
        t = mk((i128)n * m + 1, (i128)n * v);
        CHECK(it < 100000000L);
    }
}

static long long cnt_a, cnt_ab, cnt_c, n_ce, n_fam, n_flag;
static i64 max_a_bound, max_b_bound, max_c_bound;

static void report_ce(const int *Cset, int nc, const i64 *add, int na, const char *tag) {
    i64 V[64]; int m = 0;
    for (int i = 0; i < nc; i++) V[m++] = Cset[i];
    for (int i = 0; i < na; i++) V[m++] = add[i];
    Q T = jumpT(V, m);
    int beats = cmpq(T, Fval) > 0;
    printf("%s V={", tag);
    for (int i = 0; i < m; i++) printf("%s%lld", i ? "," : "", (long long)V[i]);
    printf("} T=%lld/%lld (%.9f) beatsF=%d\n", (long long)T.p, (long long)T.q, (double)T.p / T.q, beats);
    fflush(stdout);
    if (!beats) { printf("ERROR: search survivor does not beat F\n"); fflush(stdout); exit(4); }
    n_ce++;
}

/* points-only period enumeration: lcm of reduced denominators of point pieces */
static i64 lcm_pts(const PL *L) {
    i128 l = 1;
    for (int i = 0; i < L->len; i++) {
        i128 q = L->a[i].lo.q, a = l, b = q;
        while (b) { i128 t = a % b; a = b; b = t; }
        l = l / a * q;
        if (l > ((i128)1 << 40)) return -1;
    }
    return (i64)l;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: tc n changes worker nworkers\n"); return 1; }
    n = atoi(argv[1]); int ch = atoi(argv[2]); int W = atoi(argv[3]), NW = atoi(argv[4]);
    K = n - 1;
    CHECK(ch == 2 || ch == 3);
    Q ell;
    if (n % 2) { Fval = mk((i128)n * n - n + 2, 2 * (i128)n * n); ell = mk(1, (i128)n * n); }
    else { Fval = mk((i128)n * n * (n - 1) - ((i128)n * n - 2 * n - 2), 2 * (i128)n * n * (n - 1)); ell = mk(1, (i128)n * n * (n - 1)); }
    Q I0lo = mk((i128)Fval.p * ell.q - (i128)ell.p * Fval.q, (i128)Fval.q * ell.q);
    printf("# n=%d changes=%d worker=%d/%d F=%lld/%lld ell=%lld/%lld I0=[%lld/%lld, F]\n", n, ch, W, NW,
           (long long)Fval.p, (long long)Fval.q, (long long)ell.p, (long long)ell.q, (long long)I0lo.p, (long long)I0lo.q);
    clock_t t0 = clock();
    int others[64], no = 0;
    for (int v = 1; v <= K; v++) if (v != 2) others[no++] = v;
    int idx = -1;
    for (int x = 0; x < no; x++) for (int y = (ch == 3 ? x + 1 : x); y < (ch == 3 ? no : x + 1); y++) {
        idx++;
        if (idx % NW != W) continue;
        int R[3] = { 2, others[x], others[y] }; int nr = ch;
        int Cset[64], nc = 0;
        for (int v = 1; v <= K; v++) { int in = 0; for (int r = 0; r < nr; r++) if (R[r] == v) in = 1; if (!in) Cset[nc++] = v; }
        /* LC: lonely set of C in (0,F] */
        int nb = 0, capb = 4096; Q *bp = malloc(sizeof(Q) * capb);
        bp[nb++] = Fval;
        for (int i = 0; i < nc; i++) { i64 v = Cset[i];
            for (i64 m = 0; m <= v; m++) for (int s = -1; s <= 1; s += 2) {
                Q b = mk((i128)n * m + s, (i128)n * v);
                if (b.p > 0 && cmpq(b, Fval) < 0) { if (nb == capb) { capb *= 2; bp = realloc(bp, sizeof(Q) * capb); } bp[nb++] = b; } } }
        /* sort unique */
        for (int i = 1; i < nb; i++) { Q t = bp[i]; int j = i - 1; while (j >= 0 && cmpq(bp[j], t) > 0) { bp[j + 1] = bp[j]; j--; } bp[j + 1] = t; }
        int u = 0; for (int i = 0; i < nb; i++) if (u == 0 || cmpq(bp[u - 1], bp[i]) != 0) bp[u++] = bp[i]; nb = u;
        PL LC = { 0 };
        int open = 0; Q curlo = { 0, 1 }, last = { 0, 1 };
        for (int i = 0; i < nb; i++) {
            /* open segment (prev, bp[i]) */
            Q prev = i ? bp[i - 1] : (Q){ 0, 1 };
            Q mid = mk((i128)prev.p * bp[i].q + (i128)bp[i].p * prev.q, 2 * (i128)prev.q * bp[i].q);
            int lm = 1; for (int j = 0; j < nc; j++) if (!lonely(mid, Cset[j])) { lm = 0; break; }
            if (i == 0) CHECK(!lm); /* nothing lonely near 0 */
            if (lm) { if (!open) { open = 1; curlo = prev; } }
            else if (open) { pl_push(&LC, curlo, last); open = 0; }
            int lp = 1; for (int j = 0; j < nc; j++) if (!lonely(bp[i], Cset[j])) { lp = 0; break; }
            if (lp) { if (!open) { open = 1; curlo = bp[i]; } last = bp[i]; }
            else if (open) { pl_push(&LC, curlo, last); open = 0; }
        }
        if (open) pl_push(&LC, curlo, last);
        free(bp);
        /* sanity: I0 inside one piece of LC (fact 2) */
        { int ok = 0; for (int i = 0; i < LC.len; i++) if (cmpq(LC.a[i].lo, I0lo) <= 0 && cmpq(LC.a[i].hi, Fval) >= 0) ok = 1; CHECK(ok); }
        i128 L0n, L0d; longest(&LC, &L0n, &L0d);
        int dd = ch == 3 ? 6 : 4;
        i64 amax = K; while ((i128)(amax + 1) * L0n * (n - dd) <= (i128)dd * L0d) amax++;
        /* also bound with ell for logging */
        i64 amax_ell = (i64)(((i128)dd * ell.q) / ((i128)ell.p * (n - dd)));
        if (argc > 5 && amax_ell > amax) amax = amax_ell;   /* optional: use the (weaker) ell-based a bound */
        if (amax > max_a_bound) max_a_bound = amax;
        fprintf(stderr, "[w%d] R={%d,%d%s%d} LCpieces=%d L0=%.3g a<=%lld (ell-bound %lld)\n", W, R[0], R[1], nr == 3 ? "," : "", nr == 3 ? R[2] : 0,
                LC.len, (double)L0n / (double)L0d, (long long)amax, (long long)amax_ell);
        printf("# R={2,%d%s%d} LCpieces=%d L0=%.6g a-range=(%d,%lld] (ell-bound %lld)\n", R[1], nr == 3 ? "," : "", nr == 3 ? R[2] : 0, LC.len,
               (double)L0n / (double)L0d, K, (long long)amax, (long long)amax_ell);
        PL U1 = { 0 }, U2 = { 0 };
        for (i64 a = K + 1; a <= amax; a++) {
            cnt_a++;
            sub_speed(&LC, a, &U1);
            if (U1.len == 0) { i64 add[1] = { a }; printf("FAMILY1 R={2,%d,%d} a=%lld (any further speeds)\n", R[1], nr == 3 ? R[2] : 0, (long long)a);
                report_ce(Cset, nc, add, 1, "FAMILY1-check"); n_fam++; continue; }
            i128 L1n, L1d; int f1 = longest(&U1, &L1n, &L1d);
            if (L1n == 0) {
                n_flag++;
                printf("FLAG points-only U1 R={2,%d,%d} a=%lld npts=%d\n", R[1], nr == 3 ? R[2] : 0, (long long)a, U1.len);
                if (ch == 2) {
                    i64 P = lcm_pts(&U1); CHECK(P > 0);
                    for (i64 b = a + 1; b <= a + P; b++) if (covers(&U1, b, 0)) {
                        i64 add[2] = { a, b }; report_ce(Cset, nc, add, 2, "CE-pointfamily"); }
                } else { printf("FLAG unhandled three-change points-only U1 (needs manual)\n"); }
                continue;
            }
            if (ch == 2) {
                for (i64 b = a + 1; (i128)b * L1n * n < 2 * L1d; b++) {
                    if (b > max_b_bound) max_b_bound = b;
                    cnt_c++;
                    if (covers(&U1, b, f1)) { i64 add[2] = { a, b }; report_ce(Cset, nc, add, 2, "CE"); }
                }
                continue;
            }
            for (i64 b = a + 1; (i128)b * L1n * (n - 4) <= 4 * L1d; b++) {
                cnt_ab++;
                if (b > max_b_bound) max_b_bound = b;
                sub_speed(&U1, b, &U2);
                if (U2.len == 0) { i64 add[2] = { a, b }; printf("FAMILY2 R={2,%d,%d} a=%lld b=%lld\n", R[1], R[2], (long long)a, (long long)b);
                    report_ce(Cset, nc, add, 2, "FAMILY2-check"); n_fam++; continue; }
                i128 L2n, L2d; int f2 = longest(&U2, &L2n, &L2d);
                if (L2n == 0) {
                    n_flag++;
                    i64 P = lcm_pts(&U2);
                    printf("FLAG points-only U2 R={2,%d,%d} a=%lld b=%lld npts=%d period=%lld\n", R[1], R[2], (long long)a, (long long)b, U2.len, (long long)P);
                    CHECK(P > 0);
                    for (i64 c = b + 1; c <= b + P; c++) if (covers(&U2, c, 0)) {
                        i64 add[3] = { a, b, c }; report_ce(Cset, nc, add, 3, "CE-pointfamily(period)"); }
                    continue;
                }
                for (i64 c = b + 1; (i128)c * L2n * n < 2 * L2d; c++) {
                    if (c > max_c_bound) max_c_bound = c;
                    cnt_c++;
                    if (covers(&U2, c, f2)) { i64 add[3] = { a, b, c }; report_ce(Cset, nc, add, 3, "CE"); }
                }
            }
        }
        free(LC.a); free(U1.a); free(U2.a);
        fprintf(stderr, "[w%d]   done idx %d, cum time %.1fs, ce=%lld\n", W, idx, (double)(clock() - t0) / CLOCKS_PER_SEC, n_ce);
        fflush(stdout);
    }
    printf("# SUMMARY n=%d ch=%d worker=%d: counterexamples=%lld families=%lld flags=%lld a-values=%lld (a,b)-pairs=%lld c-checks=%lld max_a_bound=%lld max_b=%lld max_c=%lld time=%.1fs\n",
           n, ch, W, n_ce, n_fam, n_flag, cnt_a, cnt_ab, cnt_c, (long long)max_a_bound, (long long)max_b_bound, (long long)max_c_bound,
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
