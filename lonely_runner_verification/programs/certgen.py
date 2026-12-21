#!/usr/bin/env python3
"""Certificate generator for the two- and three-change theorems.

Usage:  python3 certgen.py 2 n [--full] (two changes; --full also lists every
        connected component of each lonely set, on L and U lines)
        python3 certgen.py 3 n        (three changes)
Writes cert<changes>_n<n>.txt in the current folder.

All arithmetic is exact (fractions.Fraction). See README for the file format;
verify.py checks a certificate without using any code from this file.
"""
import sys
from fractions import Fraction as Fr
from math import floor, ceil
from itertools import combinations

def F_of(n):
    return Fr(1, 2) - Fr(n - 2, 2 * n * n) if n % 2 else Fr(1, 2) - Fr(n * n // 2 - n - 1, n * n * (n - 1))

def lonely_pt(t, V, n):
    for v in V:
        x = (t * v) % 1
        if n * min(x, 1 - x) < 1:
            return False
    return True

def lonely_set(V, n, lo, hi):
    """Lonely times of V in [lo,hi] as sorted closed intervals [p,q] (p==q for isolated points).
    Lonely status of each v changes only at the points (m +- 1/n)/v, so it is constant
    on each open gap between consecutive breakpoints."""
    pts = {lo, hi}
    for v in V:
        for m in range(floor(lo * v) - 1, ceil(hi * v) + 2):
            for e in (Fr(1, n), Fr(-1, n)):
                t = (m + e) / v
                if lo <= t <= hi:
                    pts.add(t)
    pts = sorted(pts)
    out = []
    for x, y in zip(pts, pts[1:]):
        if lonely_pt((x + y) / 2, V, n):
            if out and out[-1][1] == x:
                out[-1][1] = y
            else:
                out.append([x, y])
    for x in pts:
        if lonely_pt(x, V, n) and not any(a <= x <= b for a, b in out):
            out.append([x, x])
    return sorted(out)

def subtract(ivs, v, n):
    """Remove the open non-lonely windows ((m-1/n)/v, (m+1/n)/v) of speed v from closed intervals."""
    res = []
    for p, q in ivs:
        cur = [[p, q]]
        for m in range(floor(p * v) - 1, floor(q * v) + 2):
            lo, hi = (m - Fr(1, n)) / v, (m + Fr(1, n)) / v
            nxt = []
            for x, y in cur:
                if hi <= x or lo >= y:
                    nxt.append([x, y]); continue
                if x <= lo: nxt.append([x, lo])
                if hi <= y: nxt.append([hi, y])
            cur = nxt
        res += cur
    return res

def covers(v, p, q, n):
    """True if speed v is non-lonely at every point of [p,q]."""
    for m in (floor(v * p), floor(v * p) + 1):
        if n * (v * p - m) > -1 and n * (v * q - m) < 1:
            return True
    return False

def lonely_point_of(v, ivs, n):
    """A point of the closed intervals ivs at which v is lonely, or None."""
    for p, q in ivs:
        x = (v * p) % 1
        if n * min(x, 1 - x) >= 1:
            return p
        m = round(v * p)           # p lies in the open window around m
        t = (m + Fr(1, n)) / v     # right end of that window: v is lonely there
        if t <= q:
            return t
    return None

def longest(ivs):
    best = max(ivs, key=lambda iv: iv[1] - iv[0])
    return best

def fmt(x):
    return f"{x.numerator}/{x.denominator}"

def jump_T(V, n):
    t = Fr(0)
    while True:
        bad = None
        for v in V:
            x = (t * v) % 1
            if n * min(x, 1 - x) < 1:
                bad = v; break
        if bad is None:
            return t
        m = round(t * bad)
        t = (m + Fr(1, n)) / bad
        if t > Fr(1, 2):
            return None

def gen2(n, out):
    k = n - 1; F = F_of(n)
    out.write(f"N {n} changes 2 F {fmt(F)}\n")
    for j in [1] + list(range(3, n)):
        C = [v for v in range(1, n) if v not in (2, j)]
        LC = lonely_set(C, n, Fr(0), F)
        p0, q0 = longest(LC)
        out.write(f"J {j} {fmt(p0)} {fmt(q0)}\n")
        if FULL:
            out.write("L " + " ".join(f"[{fmt(x)},{fmt(y)}]" for x, y in LC) + "\n")
        A = floor(Fr(4) / ((q0 - p0) * (n - 4)))
        for a in range(k + 1, A + 1):
            U = subtract(LC, a, n)
            p, q = longest(U)
            assert q > p, ("points-only", n, j, a)
            out.write(f"A {j} {a} {fmt(p)} {fmt(q)}\n")
            if FULL:
                out.write("U " + " ".join(f"[{fmt(x)},{fmt(y)}]" for x, y in U) + "\n")
            b = a + 1
            while b * (q - p) * n < 2:
                if covers(b, p, q, n):
                    x = lonely_point_of(b, U, n)
                    if x is None:
                        T = jump_T(C + [a, b], n)
                        out.write(f"X {j} {a} {b} {fmt(T) if T is not None else 'none'}\n")
                    else:
                        out.write(f"W {j} {a} {b} {fmt(x)}\n")
                b += 1

def gen3(n, out):
    k = n - 1; F = F_of(n)
    out.write(f"N {n} changes 3 F {fmt(F)}\n")
    others = [1] + list(range(3, n))
    for j1, j2 in combinations(others, 2):
        C = [v for v in range(1, n) if v not in (2, j1, j2)]
        LC = lonely_set(C, n, Fr(0), F)
        p0, q0 = longest(LC)
        out.write(f"J {j1},{j2} {fmt(p0)} {fmt(q0)}\n")
        A = floor(Fr(6) / ((q0 - p0) * (n - 6)))
        for a in range(k + 1, A + 1):
            U1 = subtract(LC, a, n)
            p1, q1 = longest(U1)
            assert q1 > p1, ("points-only U1", n, j1, j2, a)
            out.write(f"A {j1},{j2} {a} {fmt(p1)} {fmt(q1)}\n")
            B = floor(Fr(4) / ((q1 - p1) * (n - 4)))
            for b in range(a + 1, B + 1):
                U2 = subtract(U1, b, n)
                assert U2, ("empty U2", n, j1, j2, a, b)
                p2, q2 = longest(U2)
                assert q2 > p2, ("points-only U2", n, j1, j2, a, b)
                out.write(f"B {j1},{j2} {a} {b} {fmt(p2)} {fmt(q2)}\n")
                c = b + 1
                while c * (q2 - p2) * n < 2:
                    if covers(c, p2, q2, n):
                        x = lonely_point_of(c, U2, n)
                        if x is None:
                            T = jump_T(C + [a, b, c], n)
                            out.write(f"X {j1},{j2} {a} {b} {c} {fmt(T) if T is not None else 'none'}\n")
                        else:
                            out.write(f"W {j1},{j2} {a} {b} {c} {fmt(x)}\n")
                    c += 1

FULL = False
if __name__ == "__main__":
    ch, n = int(sys.argv[1]), int(sys.argv[2])
    FULL = "--full" in sys.argv
    with open(f"cert{ch}_n{n}{'_full' if FULL else ''}.txt", "w") as out:
        (gen2 if ch == 2 else gen3)(n, out)
