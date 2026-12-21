# How long can the lonely runner wait?

Code, data, formal proofs and computer certificates for the paper
*How long can the lonely runner wait?* by Efrain Calles-Arnaiz
([PDF](paper/first_lonely_time.pdf), [LaTeX source](paper/first_lonely_time.tex)).

## The question

Take n runners on a circular track of length 1, one standing still and the others
with distinct positive integer speeds V = {v₁, …, v_{n−1}}. A runner with speed v is
**lonely** at time t if ‖t v‖ ≥ 1/n, where ‖x‖ is the distance from x to the nearest
integer. The Lonely Runner Conjecture says every such V has a time at which all moving
runners are lonely. This project asks **how long that can take**: T(V) is the first
lonely time in (0, 1), and τ(n) is the largest T(V) over all speed sets that have one.

## Main results

* **Best replacement of speed 2 (Theorem 3.5).** Start from S′ = {1, 3, 4, …, n−1}
  and add one speed w. The latest first lonely time is

  - F(n) = 1/2 − (n−2)/(2n²) for odd n, attained only by w = n;
  - F(n) = 1/2 − (n²/2 − n − 1)/(n²(n−1)) for even n, attained only by w = n(n−1).

  So τ(n) ≥ F(n) (Corollary 3.6).
* **Keeping speed 2 never wins (Corollary 4.2).** Any set containing speed 2 has
  T(V) ≤ 1/2 − 1/(2n) < F(n).
* **Two and three changes (Theorems 5.5 and 5.6).** Replace two speeds of
  {1, 2, …, n−1}, speed 2 among them, by two new speeds: no such set beats F(n) for
  9 ≤ n ≤ 57. With three replaced speeds, none beats F(n) for 10 ≤ n ≤ 30. These are computer-assisted, with certificates checked by an
  independent program.
* **Small n are different.** For n = 6, 7, 8, 9 there are sets that beat F(n), for
  example T(1, 5, 6, 7, 8) = 19/42 for n = 6.
* **Conjecture 7.1.** τ(n) = F(n) for every n ≥ 10.

## How each result is checked

| Result | By hand (paper) | Lean 4 | Computer certificate |
|---|---|---|---|
| Lemma 2.2, Lemma 3.4, Theorem 4.1, Corollary 4.2 | ✓ | ✓ | |
| Gap Lemma (Lemma 3.1) | ✓ | ✓ | |
| Theorem 3.5 and Corollary 3.6 | ✓ | ✓ | |
| Theorem 5.5 (two changes, 9 ≤ n ≤ 57) | reduction only | | ✓ (`verify.py`, plus C++ cross-check) |
| Theorem 5.6 (three changes, 10 ≤ n ≤ 30) | reduction only | | ✓ (`verify.py`, plus C cross-check) |
| Table values (n = 3 to 60) | | | `c/lonely.c` → `data/first_lonely_times.csv` |

## Repository contents

| Path | What it is |
|---|---|
| `paper/` | The paper: `first_lonely_time.tex` and the compiled PDF |
| `c/lonely.c` | Exact-arithmetic C program that computes first lonely times |
| `data/first_lonely_times.csv` | The paper's values for n = 3 to 60, produced by `lonely.c` |
| `LonelyRunner/`, `LonelyRunner.lean`, `CheckAxioms.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Lean 4 + Mathlib formalization (section below) |
| `lonely_runner_verification/` | Certificates, the independent checker `verify.py`, cross-check programs and logs for Theorems 5.5 and 5.6 (it has its own README) |

## Reproduce the CSV

Needs gcc or clang (the program uses `__int128`).

```
cd c
cc -O2 -o lonely lonely.c
./lonely table 60 > ../data/first_lonely_times.csv
```

Other modes:

```
./lonely set 7 1 3 4 5 7 18     # first lonely time of one set (prints 19/42)
./lonely onechange n cap        # best single change, added speeds up to cap
```

## Check the certificates

Python 3.8 or later, standard library only.

```
cd lonely_runner_verification/programs
python3 verify.py ../certificates/cert2_n*.txt     # two changes, about 1 minute
python3 verify.py ../certificates/cert3_n*.txt     # three changes, about 15 minutes
```

Each file prints `OK` with counts, or `FAIL` with the first problem found. The small
exceptions (n = 7, 8 for two changes; n = 8, 9 for three changes) are printed with their
exact first lonely times.

## License

MIT; see [LICENSE](LICENSE).

## Lean 4 formalization

Machine-checked proofs (Lean 4 + Mathlib) of the analytic results of the paper.
Every theorem listed below is proved completely: `CheckAxioms.lean` shows that each one
depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
and no file contains `sorry`.

Toolchain: `leanprover/lean4:v4.37.0-rc2`, Mathlib commit `9f5e3ee2`.

### Build

```
lake exe cache get        # downloads prebuilt Mathlib (a few minutes)
lake build                # builds the four files below
lake env lean CheckAxioms.lean
```

### Definitions (Definition 1.1)

| Lean | Paper |
|---|---|
| `nd x` | ‖x‖, distance from x to the nearest integer |
| `Lonely n v t` | speed v is lonely at t: ‖t v‖ ≥ 1/n |
| `LonelyTime n V t` | every speed of V is lonely at t |
| `Sprime n` | S′ = {1, 3, 4, …, n−1} |
| `Fodd n`, `Feven n` | F(n) for odd / even n |

First lonely times are expressed without a minimum: "T(V) = F" is stated as
"F is a lonely time and no t in (0, F) is", and "T(V) ≤ x" as "there is a lonely time in (0, x]".

### What is proved

| Lean theorem (file) | Paper |
|---|---|
| `lonelyTime_one_sub`, `exists_lonely_le_half` (Basic) | Lemma 2.2: symmetry, T(V) ≤ 1/2 |
| `lonelyTime_one_div_n` (Basic) | Lemma 3.4: no multiple of n ⇒ 1/n is a lonely time |
| `even_speed_bound` (Basic) | Theorem 4.1: even speed e ⇒ T(V) ≤ 1/2 − 1/(ne) |
| `speed_two_bound` (Basic) | Corollary 4.2: speed 2 ⇒ T(V) ≤ 1/2 − 1/(2n) |
| `multiple_of_inv_n` (GapLemma) | core of Lemma 3.1: ‖k t‖ ≥ 1/n for 1 ≤ k ≤ n−1 ⇒ t ∈ (1/n)ℤ |
| `gap_lemma` (GapLemma) | Lemma 3.1 (Gap Lemma) |
| `extremal_odd`, `extremal_even` (Extremal) | Theorem 3.5, attained value: T(S′ ∪ {n}) = F(n) (odd n ≥ 5), T(S′ ∪ {n(n−1)}) = F(n) (even n ≥ 6) |
| `lower_bound_odd`, `lower_bound_even` (Extremal) | Corollary 3.6: a set of n−1 distinct positive speeds with first lonely time exactly F(n), so τ(n) ≥ F(n) |
| `Fodd_gt`, `Feven_gt` (Extremal) | F(n) > 1/2 − 1/(2n) |
| `speed_two_below_Fodd`, `speed_two_below_Feven` (Extremal) | Corollary 4.2 + 3.6: sets containing speed 2 stay strictly below F(n) |
| `replace2_odd`, `replace2_even` (Replace2) | Theorem 3.5, optimality and uniqueness: for every w ∉ S′, S′ ∪ {w} has a lonely time ≤ F(n), strictly below F(n) unless w = n (odd n) or w = n(n−1) (even n) |

The even case of `replace2_even` uses a slightly different argument from the paper: if
(n−1) ∤ c, the speed nc is at distance ≥ 1/(n−1) from the integers at t = 1/2 − E(n),
because gcd(n/2 − 1, n − 1) = 1.

### Not formalized

* The computer-assisted Theorems 5.5 and 5.6 (two and three changes) and the reduction behind
  them (General Gap Lemma 5.1, covering bound 5.2, one-window Lemma 5.3, Proposition 5.4).
  These are checked by the exact-arithmetic certificates and the independent checker in the
  `lonely_runner_verification/` folder.
* Lemma 7.2, Appendix A (algorithm correctness) and the exact first lonely time of
  S′ ∪ {nc} for every c (only the optimality bound above is formalized).
