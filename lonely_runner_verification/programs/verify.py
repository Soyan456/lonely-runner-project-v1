#!/usr/bin/env python3
"""Independent checker for the certificates of the two- and three-change theorems.

Usage: python3 verify.py cert2_n19.txt [more files ...]

Shares no code with certgen.py. Uses only exact rational arithmetic.
What is checked (see the paper, Appendix B):
  * F(n) is recomputed from its formula.
  * Every removed set {2,j} (two changes) or {2,j1,j2} (three changes) has a J line whose
    interval lies in (0,F] and on which every remaining speed is lonely.  From its length L0
    the bound on the smallest added speed a is recomputed: a <= 4/(L0(n-4)) or 6/(L0(n-6)).
  * Every a up to that bound has an A line whose interval lies in (0,F] and on which every
    speed of C and a is lonely.  For two changes, every b with b*L*n < 2 is examined; for
    three changes, every b <= 4/(L1(n-4)) has a B line whose interval is lonely for C, a, b,
    and every c with c*L2*n < 2 is examined.
  * A last speed that does NOT cover the whole interval leaves a lonely point in it (checked
    here by direct computation).  A last speed that DOES cover it needs a W line: a time
    x in (0,F] at which every speed of the full set is lonely (checked directly), or an
    X line, which is accepted only if the exact first lonely time computed here exceeds F.
"""
import sys
from fractions import Fraction as Q
from math import floor
from itertools import combinations

def frac(s):
    a, b = s.split('/')
    return Q(int(a), int(b))

def F_formula(n):
    if n % 2:
        return Q(1, 2) - Q(n - 2, 2 * n * n)
    return Q(1, 2) - Q(n * n - 2 * n - 2, 2 * n * n * (n - 1))   # = 1/2 - (n^2/2-n-1)/(n^2(n-1))

def dist_int(x):
    f = x - floor(x)
    return min(f, 1 - f)

def is_lonely_at(x, speeds, n):
    return all(n * dist_int(x * v) >= 1 for v in speeds)

def lonely_on_interval(p, q, v, n):
    """v is lonely at every point of [p,q] (p<q): v*[p,q] lies in one arc [m+1/n, m+1-1/n]."""
    m = floor(v * p)
    return n * (v * p - m) >= 1 and n * (m + 1 - v * q) >= 1

def nonlonely_on_interval(p, q, v, n):
    """v is non-lonely at every point of [p,q]: v*[p,q] lies in one open window (m-1/n, m+1/n)."""
    for m in range(floor(v * p) - 1, floor(v * p) + 3):
        if n * (v * p - m) > -1 and n * (v * q - m) < 1:
            return True
    return False

def exact_first_lonely(speeds, n):
    """Exact first lonely time by repeatedly jumping past the window of a non-lonely speed."""
    t = Q(0)
    while t <= Q(1, 2):
        culprit = next((v for v in speeds if n * dist_int(t * v) < 1), None)
        if culprit is None:
            return t
        m = floor(t * culprit + Q(1, 2))          # nearest integer to t*v
        t = (n * m + 1) / Q(n * culprit)
    return None

class Fail(Exception):
    pass

def need(cond, msg):
    if not cond:
        raise Fail(msg)

def check_interval(p, q, speeds, n, F, what):
    need(Q(0) < p < q <= F, f"{what}: interval [{p},{q}] not a positive-length subinterval of (0,F]")
    for v in speeds:
        need(lonely_on_interval(p, q, v, n), f"{what}: speed {v} not lonely on [{p},{q}]")

def verify(path):
    lines = [l.split() for l in open(path) if l.strip()]
    head = lines[0]
    n, changes, F = int(head[1]), int(head[3]), frac(head[5])
    need(F == F_formula(n), "F differs from formula")
    k = n - 1
    others = [1] + list(range(3, n))
    J, A, B, W, X = {}, {}, {}, {}, {}
    for l in lines[1:]:
        tag = l[0]
        if tag == 'J':
            J[l[1]] = (frac(l[2]), frac(l[3]))
        elif tag == 'A':
            A[(l[1], int(l[2]))] = (frac(l[3]), frac(l[4]))
        elif tag == 'B':
            B[(l[1], int(l[2]), int(l[3]))] = (frac(l[4]), frac(l[5]))
        elif tag == 'W':
            W[tuple([l[1]] + [int(z) for z in l[2:-1]])] = frac(l[-1])
        elif tag == 'X':
            X[tuple([l[1]] + [int(z) for z in l[2:-1]])] = l[-1]
    stats = dict(removed_sets=0, a_values=0, b_values=0, last_speed_checks=0, witnesses=0, max_a=0, max_b=0, max_last=0)
    exceptions = []

    def last_speed(key, base, p, q):
        """examine every last speed s with s*(q-p)*n < 2; returns nothing, raises on failure"""
        s = key[-1] + 1
        while s * (q - p) * n < 2:
            stats['last_speed_checks'] += 1
            stats['max_last'] = max(stats['max_last'], s)
            if nonlonely_on_interval(p, q, s, n):
                kk = key + (s,)
                if kk in W:
                    x = W[kk]
                    need(Q(0) < x <= F and is_lonely_at(x, base + [s], n), f"bad witness {kk}")
                    stats['witnesses'] += 1
                else:
                    need(kk in X, f"no witness for {kk}")
                    T = exact_first_lonely(base + [s], n)
                    need(T is None or T > F, f"X line {kk} but T={T} <= F")
                    exceptions.append((sorted(base + [s]), T))
            s += 1

    if changes == 2:
        removed = [(str(j),) for j in others]
    else:
        removed = [(f"{j1},{j2}",) for j1, j2 in combinations(others, 2)]
    for (key,) in removed:
        rem = {2} | {int(z) for z in key.split(',')}
        C = [v for v in range(1, n) if v not in rem]
        need(key in J, f"missing J line for removed set {key}")
        p0, q0 = J[key]
        check_interval(p0, q0, C, n, F, f"J {key}")
        stats['removed_sets'] += 1
        bound_a = floor(Q(2 * changes) / ((q0 - p0) * (n - 2 * changes)))
        for a in range(k + 1, bound_a + 1):
            stats['a_values'] += 1; stats['max_a'] = max(stats['max_a'], a)
            need((key, a) in A, f"missing A line {key} {a}")
            p1, q1 = A[(key, a)]
            check_interval(p1, q1, C + [a], n, F, f"A {key} {a}")
            if changes == 2:
                last_speed((key, a), C + [a], p1, q1)
            else:
                bound_b = floor(Q(4) / ((q1 - p1) * (n - 4)))
                for b in range(a + 1, bound_b + 1):
                    stats['b_values'] += 1; stats['max_b'] = max(stats['max_b'], b)
                    need((key, a, b) in B, f"missing B line {key} {a} {b}")
                    p2, q2 = B[(key, a, b)]
                    check_interval(p2, q2, C + [a, b], n, F, f"B {key} {a} {b}")
                    last_speed((key, a, b), C + [a, b], p2, q2)
    return n, changes, F, stats, exceptions

if __name__ == "__main__":
    ok = True
    for path in sys.argv[1:]:
        try:
            n, ch, F, st, exc = verify(path)
            ex = "; ".join(f"{tuple(s)} T={T}" for s, T in exc) or "none"
            print(f"OK  n={n} changes={ch} F={F} {st} exceptions: {ex}", flush=True)
        except Fail as e:
            ok = False
            print(f"FAIL {path}: {e}", flush=True)
    sys.exit(0 if ok else 1)
