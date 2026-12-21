/* bf.c -- independent brute-force cross-check: all R={2,j1,j2}, k<a<b<c<=M, exact T by jumping.
 * usage: bf n M */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef __int128 i128; typedef int64_t i64;
static int n;
static i64 g(i64 a, i64 b) { while (b) { i64 t = a % b; a = b; b = t; } return a; }
/* returns T = p/q exactly (first lonely time) */
static void T(const i64 *V, int m, i64 *P, i64 *Qd) {
    i64 p = 0, q = 1;
    for (;;) {
        int bad = -1;
        for (int i = 0; i < m; i++) { i64 x = (V[i] * p) % q; i64 d = x < q - x ? x : q - x; if (n * d < q) { bad = i; break; } }
        if (bad < 0) break;
        i64 v = V[bad]; i64 tv = v * p, fl = tv / q, fr = tv - fl * q;
        i64 mm = (n * fr < q) ? fl : fl + 1;
        p = n * mm + 1; q = n * v; i64 gg = g(p, q); p /= gg; q /= gg;
    }
    *P = p; *Qd = q;
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); int M = atoi(argv[2]); int K = n - 1;
    i64 Fp, Fq;
    if (n % 2) { Fp = (i64)n * n - n + 2; Fq = 2LL * n * n; } else { Fp = (i64)n * n * (n - 1) - ((i64)n * n - 2 * n - 2); Fq = 2LL * n * n * (n - 1); }
    long cnt = 0;
    for (int j1 = 1; j1 <= K; j1++) for (int j2 = j1 + 1; j2 <= K; j2++) {
        if (j1 == 2 || j2 == 2) continue;
        i64 V[64]; int m = 0;
        for (int v = 1; v <= K; v++) if (v != 2 && v != j1 && v != j2) V[m++] = v;
        /* quick prefilter: T of C alone must exceed F? no -- adding speeds only raises T, so T(V) >= T(C). no prune. */
        for (int a = K + 1; a <= M; a++) for (int b = a + 1; b <= M; b++) for (int c = b + 1; c <= M; c++) {
            V[m] = a; V[m + 1] = b; V[m + 2] = c; i64 p, q; T(V, m + 3, &p, &q);
            if ((i128)p * Fq > (i128)Fp * q) { cnt++; printf("BF V={"); for (int i = 0; i < m + 3; i++) printf("%s%lld", i ? "," : "", (long long)V[i]); printf("} T=%lld/%lld\n", (long long)p, (long long)q); }
        }
    }
    printf("# BF n=%d M=%d total=%ld\n", n, M, cnt);
}
