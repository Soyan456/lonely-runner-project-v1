# Lean 4 formalization: "How long can the lonely runner wait?"

Machine-checked proofs (Lean 4 + Mathlib) of the analytic results of the paper.
Every theorem listed below is proved completely: `CheckAxioms.lean` shows that each one
depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
and no file contains `sorry`.

Toolchain: `leanprover/lean4:v4.37.0-rc2`, Mathlib commit `9f5e3ee2`.

## Build

```
lake exe cache get        # downloads prebuilt Mathlib (a few minutes)
lake build                # builds the four files below
lake env lean CheckAxioms.lean
```

## Definitions (Definition 1.1)

| Lean | Paper |
|---|---|
| `nd x` | ‖x‖, distance from x to the nearest integer |
| `Lonely n v t` | speed v is lonely at t: ‖t v‖ ≥ 1/n |
| `LonelyTime n V t` | every speed of V is lonely at t |
| `Sprime n` | S′ = {1, 3, 4, …, n−1} |
| `Fodd n`, `Feven n` | F(n) for odd / even n |

First lonely times are expressed without a minimum: "T(V) = F" is stated as
"F is a lonely time and no t in (0, F) is", and "T(V) ≤ x" as "there is a lonely time in (0, x]".

## What is proved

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

## Not formalized

* The computer-assisted Theorems 5.5 and 5.6 (two and three changes) and the reduction behind
  them (General Gap Lemma 5.1, covering bound 5.2, one-window Lemma 5.3, Proposition 5.4).
  These are checked by the exact-arithmetic certificates and the independent checker in the
  separate verification package.
* Lemma 7.2, Appendix A (algorithm correctness) and the exact first lonely time of
  S′ ∪ {nc} for every c (only the optimality bound above is formalized).
