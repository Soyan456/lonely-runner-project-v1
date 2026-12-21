# Verification package for "How long can the lonely runner wait?"

This package lets anyone re-check the two computer-assisted theorems of the paper
(Theorem 5.5: two changes, 9 ≤ n ≤ 57; Theorem 5.6: three changes, 10 ≤ n ≤ 30)
without trusting the program that found the proofs. Everything uses exact rational
arithmetic; no floating-point number enters any decision.

## Quick check (Python 3.8+, standard library only)

```
cd programs
python3 verify.py ../certificates/cert2_n*.txt     # two changes, n = 7..57   (about 1 minute)
python3 verify.py ../certificates/cert3_n*.txt     # three changes, n = 8..30 (about 15 minutes)
```

Each certificate prints `OK` with counts, or `FAIL` with the first problem found.
The exceptions (n = 7, 8 for two changes; n = 8, 9 for three changes) are printed
with their exact first lonely times, computed by the checker itself.

## What is in the package

| Folder | Contents |
|---|---|
| `programs/certgen.py` | Generates the certificates (Python, exact fractions). `python3 certgen.py 2 n` or `3 n`; add `--full` to also list every connected component of every lonely set (two changes). |
| `programs/verify.py` | Independent checker; shares no code with `certgen.py`. Its checks are listed at the top of the file and in Appendix B of the paper. |
| `certificates/` | `cert2_n7.txt` … `cert2_n57.txt` and `cert3_n8.txt` … `cert3_n30.txt`. |
| `full_examples/` | Two-change certificates for n = 19 and 20 with every lonely-set component listed (`L` and `U` lines). |
| `logs/verify2_log.txt`, `logs/verify3_log.txt` | Output of `verify.py` on all certificates, with the counts and largest speeds used in Appendix C. |
| `programs/independent_cpp/lr2.cpp` | Separate C++ implementation of the two-change proof (own exact rational type; bound from the interval I0; every candidate confirmed by an exact first-lonely-time computation). Log: `logs/independent_cpp_log.txt` (n = 7..57). |
| `programs/three_change_c/tc.c`, `bf.c` | Separate C implementation of the three-change check, and a brute-force program that computes the first lonely time of every three-change set with added speeds up to a cap. Log: `logs/three_change_c_log.txt`. |
| `programs/search/` | The capped searches of Section 6 (`bb.c`), the exact first-lonely-time routine (`fl.h`) and the first Python version of the two-change check (`prove2.py`). |

## Certificate format

One item per line; all numbers are exact fractions `p/q`. `R` names the removed speeds
other than 2 (for example `6`, or `4,10` for three changes).

```
N n changes r F F(n)
J R p0 q0                 interval J0 used for removed set {2} ∪ R
A R a1 p1 q1              interval J1 for first added speed a1
B R a1 a2 p2 q2           interval J2 for second added speed a2 (three changes)
W R ... s x               witness: x in (0, F(n)] is a lonely time of the full set
X R ... s T               exception: the full set has first lonely time T > F(n)
```

The checker requires a `J` line for every removed set containing 2, an `A` line for every
a1 up to the bound 2r/(L0(n−2r)), a `B` line for every a2 up to 4/(L1(n−4)) (three
changes), and for every last speed s with s·n·L < 2 either a direct proof that s leaves a
lonely point in its interval, or a `W` line whose witness it checks, or an `X` line whose
first lonely time it recomputes. See Proposition 5.4 of the paper for why these bounds
cover every possible speed.

## Regenerating

```
cd programs
for n in $(seq 7 57); do python3 certgen.py 2 $n; done     # a few minutes
for n in $(seq 8 30); do python3 certgen.py 3 $n; done     # about 15 minutes
```
