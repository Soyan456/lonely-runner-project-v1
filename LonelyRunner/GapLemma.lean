/-
  Part 2: the Gap Lemma (Lemma 3.1).

  Core fact (proved here by a pigeonhole argument on n boxes of width 1/n):
  if every multiple i·t with 1 ≤ i ≤ n-1 is at distance ≥ 1/n from the integers,
  then t is a multiple of 1/n.
-/
import LonelyRunner.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat

namespace LonelyRunner

/-- The speed set `S' = {1, 3, 4, …, n-1}`: the standard set with speed 2 removed. -/
def Sprime (n : ℕ) : Finset ℕ := (Finset.Icc 1 (n - 1)).erase 2

lemma mem_Sprime {n i : ℕ} : i ∈ Sprime n ↔ 1 ≤ i ∧ i ≤ n - 1 ∧ i ≠ 2 := by
  unfold Sprime; simp only [Finset.mem_erase, Finset.mem_Icc]; tauto

section Core

variable {n : ℕ} {t : ℝ}

/-- fractional part of `i t` -/
noncomputable def P (t : ℝ) (i : ℕ) : ℝ := Int.fract ((i : ℝ) * t)

/-- Two of the points `P i`, `P j` (`i ≠ j < n`), shifted by any integer, stay `≥ 1/n` apart,
provided all multiples `k t`, `1 ≤ k ≤ n-1`, are at distance `≥ 1/n` from the integers. -/
lemma far_apart (hall : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → (1 : ℝ) / n ≤ nd ((k : ℝ) * t))
    {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) (m : ℤ) :
    (1 : ℝ) / n ≤ |P t a - P t b + m| := by
  -- P a - P b + m = (a - b) t + K for an integer K
  have hK : P t a - P t b + m = ((a : ℝ) - b) * t
      + ((m - ⌊(a : ℝ) * t⌋ + ⌊(b : ℝ) * t⌋ : ℤ) : ℝ) := by
    unfold P Int.fract; push_cast; ring
  rw [hK]
  have hle : nd (((a : ℝ) - b) * t) ≤ |((a : ℝ) - b) * t
      + ((m - ⌊(a : ℝ) * t⌋ + ⌊(b : ℝ) * t⌋ : ℤ) : ℝ)| := by
    rw [← nd_add_int _ (m - ⌊(a : ℝ) * t⌋ + ⌊(b : ℝ) * t⌋)]
    have := nd_le_abs_sub (((a : ℝ) - b) * t + ((m - ⌊(a : ℝ) * t⌋ + ⌊(b : ℝ) * t⌋ : ℤ) : ℝ)) 0
    simpa using this
  refine le_trans ?_ hle
  rcases lt_or_gt_of_ne hab with h | h
  · -- a < b : use k = b - a and nd (-x) = nd x
    have hk := hall (b - a) (by omega) (by omega)
    have : ((a : ℝ) - b) * t = -(((b - a : ℕ) : ℝ) * t) := by
      rw [Nat.cast_sub h.le]; ring
    rw [this, nd_neg]; exact hk
  · have hk := hall (a - b) (by omega) (by omega)
    have : ((a : ℝ) - b) * t = ((a - b : ℕ) : ℝ) * t := by rw [Nat.cast_sub h.le]
    rw [this]; exact hk

/-- The box of a point: `⌊n · P i⌋`, a natural number below `n`. -/
noncomputable def box (n : ℕ) (t : ℝ) (i : ℕ) : ℕ := (⌊(n : ℝ) * P t i⌋).toNat

lemma box_spec (hn : 0 < n) (i : ℕ) :
    (box n t i : ℝ) ≤ n * P t i ∧ n * P t i < box n t i + 1 ∧ box n t i < n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ P t i := Int.fract_nonneg _
  have h1 : P t i < 1 := Int.fract_lt_one _
  have hfl0 : 0 ≤ ⌊(n : ℝ) * P t i⌋ := Int.floor_nonneg.mpr (by positivity)
  have hcast : ((box n t i : ℕ) : ℝ) = ((⌊(n : ℝ) * P t i⌋ : ℤ) : ℝ) := by
    unfold box
    have : ((⌊(n : ℝ) * P t i⌋.toNat : ℕ) : ℤ) = ⌊(n : ℝ) * P t i⌋ := Int.toNat_of_nonneg hfl0
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast]; exact Int.floor_le _
  · rw [hcast]; exact Int.lt_floor_add_one _
  · have hlt : (⌊(n : ℝ) * P t i⌋ : ℝ) < n := by
      calc (⌊(n : ℝ) * P t i⌋ : ℝ) ≤ n * P t i := Int.floor_le _
        _ < n * 1 := by exact mul_lt_mul_of_pos_left h1 hnR
        _ = n := by ring
    have : ((box n t i : ℕ) : ℝ) < n := by rw [hcast]; exact hlt
    exact_mod_cast this

/-- **Core lemma.** If `‖k t‖ ≥ 1/n` for all `1 ≤ k ≤ n-1` (and `n ≥ 2`), then `t ∈ (1/n) ℤ`. -/
theorem multiple_of_inv_n (hn : 2 ≤ n)
    (hall : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → (1 : ℝ) / n ≤ nd ((k : ℝ) * t)) :
    ∃ j : ℤ, t = j / n := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  -- the box map on `Fin n`
  let f : Fin n → Fin n := fun i => ⟨box n t i, (box_spec (t := t) hn0 i).2.2⟩
  have finj : Function.Injective f := by
    intro a b hfab
    by_contra hne
    have hne' : (a : ℕ) ≠ b := fun h => hne (Fin.ext h)
    have hb : box n t a = box n t b := by
      have := congrArg Fin.val hfab; simpa [f] using this
    obtain ⟨ha1, ha2, -⟩ := box_spec (t := t) hn0 a
    obtain ⟨hb1, hb2, -⟩ := box_spec (t := t) hn0 b
    rw [hb] at ha1 ha2
    have hfar := far_apart hall a.isLt b.isLt hne' 0
    simp only [Int.cast_zero, add_zero] at hfar
    have hA : (P t a - P t b) * n < 1 := by nlinarith
    have hB : (P t b - P t a) * n < 1 := by nlinarith
    have : |P t a - P t b| < 1 / n := by
      rw [abs_sub_lt_iff, lt_div_iff₀ hnR, lt_div_iff₀ hnR]; exact ⟨hA, hB⟩
    linarith
  have fsurj : Function.Surjective f := Finite.injective_iff_surjective.mp finj
  -- σ k : the index whose point lies in box k
  choose σ hσ using fsurj
  have hboxσ : ∀ k : Fin n, box n t (σ k) = k := fun k => by
    have := congrArg Fin.val (hσ k); simpa [f] using this
  -- offsets δ k = P (σ k) - k/n ∈ [0, 1/n)
  let δ : Fin n → ℝ := fun k => P t (σ k) - (k : ℝ) / n
  have hδ0 : ∀ k, 0 ≤ δ k := fun k => by
    obtain ⟨h1, -, -⟩ := box_spec (t := t) hn0 (σ k)
    rw [hboxσ k] at h1
    simp only [δ]; rw [sub_nonneg, div_le_iff₀ hnR]; linarith
  have hδ1 : ∀ k, δ k < 1 / n := fun k => by
    obtain ⟨-, h2, -⟩ := box_spec (t := t) hn0 (σ k)
    rw [hboxσ k] at h2
    simp only [δ]; rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hnR]; linarith
  -- the point in box 0 is the point 0 = P 0
  have hσ0 : (σ ⟨0, hn0⟩ : ℕ) = 0 := by
    have hf0 : f ⟨0, hn0⟩ = ⟨0, hn0⟩ := by
      apply Fin.ext; simp [f, box, P]
    have := finj ((hσ ⟨0, hn0⟩).trans hf0.symm)
    exact congrArg Fin.val this
  have hδzero : δ ⟨0, hn0⟩ = 0 := by
    simp only [δ]; rw [hσ0]; simp [P]
  -- monotonicity: δ k ≤ δ (k+1)
  have hmono : ∀ k : ℕ, (hk : k + 1 < n) → δ ⟨k, by omega⟩ ≤ δ ⟨k + 1, hk⟩ := by
    intro k hk
    have hne : (σ ⟨k + 1, hk⟩ : ℕ) ≠ σ ⟨k, by omega⟩ := by
      intro h
      have := congrArg (box n t) h
      rw [hboxσ, hboxσ] at this; simp at this
    have hfar := far_apart hall (σ ⟨k + 1, hk⟩).isLt (σ ⟨k, by omega⟩).isLt hne 0
    simp only [Int.cast_zero, add_zero] at hfar
    have e1 := hδ0 ⟨k, by omega⟩; have e2 := hδ1 ⟨k + 1, hk⟩
    have e3 := hδ0 ⟨k + 1, hk⟩; have e4 := hδ1 ⟨k, by omega⟩
    simp only [δ] at e1 e2 e3 e4 ⊢
    push_cast at e1 e2 e3 e4 ⊢
    have hpos : 0 ≤ P t (σ ⟨k + 1, hk⟩) - P t (σ ⟨k, by omega⟩) := by
      have : (k : ℝ) / n + 1 / n = ((k : ℝ) + 1) / n := by ring
      linarith
    rw [abs_of_nonneg hpos] at hfar
    have : ((k : ℝ) + 1) / n = (k : ℝ) / n + 1 / n := by ring
    linarith
  -- wrap-around: δ (n-1) ≤ δ 0
  have hwrap : δ ⟨n - 1, by omega⟩ ≤ δ ⟨0, hn0⟩ := by
    have hne : (σ ⟨0, hn0⟩ : ℕ) ≠ σ ⟨n - 1, by omega⟩ := by
      intro h
      have := congrArg (box n t) h
      rw [hboxσ, hboxσ] at this; simp at this; omega
    have hfar := far_apart hall (σ ⟨0, hn0⟩).isLt (σ ⟨n - 1, by omega⟩).isLt hne 1
    have e1 := hδ0 ⟨0, hn0⟩; have e2 := hδ1 ⟨n - 1, by omega⟩
    simp only [δ] at e1 e2 ⊢
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hn1] at e2 ⊢
    simp only [Nat.cast_zero, zero_div, sub_zero, Int.cast_one] at e1 hfar ⊢
    have hnn : ((n : ℝ) - 1) / n = 1 - 1 / n := by field_simp
    rw [hnn] at e2 ⊢
    have hpos : 0 ≤ P t (σ ⟨0, hn0⟩) - P t (σ ⟨n - 1, by omega⟩) + 1 := by linarith
    rw [abs_of_nonneg hpos] at hfar
    linarith
  -- hence every δ k ≤ 0, by downward induction
  have hall0 : ∀ d : ℕ, (hd : d < n) → δ ⟨n - 1 - d, by omega⟩ ≤ 0 := by
    intro d
    induction d with
    | zero => intro _; simpa [hδzero] using hwrap
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hmono (n - 1 - (d + 1)) (by omega)
      have heq : (⟨n - 1 - (d + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ := by
        apply Fin.ext; simp; omega
      rw [heq] at h2
      exact le_trans h2 h1
  -- the point P 1 = fract t sits in some box k with offset 0
  have h1n : 1 < n := by omega
  obtain ⟨k, hk⟩ : ∃ k : Fin n, σ k = ⟨1, h1n⟩ := by
    refine ⟨f ⟨1, h1n⟩, ?_⟩
    apply finj; rw [hσ]
  have hδk : δ k = 0 := by
    have := hall0 (n - 1 - k) (by omega)
    have heq : (⟨n - 1 - (n - 1 - k), by omega⟩ : Fin n) = k := by
      apply Fin.ext; simp; omega
    rw [heq] at this
    exact le_antisymm this (hδ0 k)
  simp only [δ, hk, P] at hδk
  simp only [Nat.cast_one, one_mul] at hδk
  have hfr : Int.fract t = (k : ℝ) / n := by linarith
  refine ⟨n * ⌊t⌋ + k, ?_⟩
  have ht : t = ⌊t⌋ + Int.fract t := (Int.floor_add_fract t).symm
  rw [hfr] at ht
  exact ht.trans (by push_cast; field_simp)

end Core

/-! ### Lemma 3.1 (Gap Lemma) -/

/-- **Gap Lemma.** If `1/n ≤ t ≤ 1/2` and every speed of `S'` is lonely at `t`, then `t` is a
multiple of `1/n` or `t > 1/2 - 1/(2n)`. -/
theorem gap_lemma {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht1 : 1 / (n : ℝ) ≤ t) (_ht2 : t ≤ 1 / 2)
    (h : LonelyTime n (Sprime n) t) :
    (∃ j : ℤ, t = j / n) ∨ 1 / 2 - 1 / (2 * (n : ℝ)) < t := by
  by_cases hfar : 1 / 2 - 1 / (2 * (n : ℝ)) < t
  · exact Or.inr hfar
  left
  have hfar' : t ≤ 1 / 2 - 1 / (2 * (n : ℝ)) := le_of_not_gt hfar
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply multiple_of_inv_n (by omega)
  intro k hk1 hk2
  by_cases hk : k = 2
  · -- speed 2 is lonely too, because 2t ∈ [2/n, 1 - 1/n]
    subst hk
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlow : 1 / (n : ℝ) ≤ 2 * t := by
      have : (0 : ℝ) < 1 / n := by positivity
      linarith
    have hhigh : 2 * t ≤ 1 - 1 / (n : ℝ) := by
      have : 1 / (2 * (n : ℝ)) = (1 / n) / 2 := by ring
      linarith
    have hpos : (0 : ℝ) < 1 / n := by positivity
    unfold nd
    push_cast
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact le_min hlow (by linarith)
  · have := h k (mem_Sprime.mpr ⟨hk1, hk2, hk⟩)
    unfold Lonely at this
    rwa [mul_comm] at this

end LonelyRunner
