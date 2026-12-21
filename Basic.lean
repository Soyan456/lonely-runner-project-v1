/-
  How long can the lonely runner wait?  —  Lean 4 formalization, part 1: basics.

  Paper references: Definition 1.1, Lemma 2.2 (symmetry), Lemma 3.4 (multiple of n),
  Theorem 4.1 (even speeds), Corollary 4.2 (speed 2).
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace LonelyRunner

/-- `nd x` is ‖x‖, the distance from `x` to the nearest integer. -/
noncomputable def nd (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

lemma nd_nonneg (x : ℝ) : 0 ≤ nd x := by
  unfold nd
  have h1 := Int.fract_nonneg x
  have h2 := Int.fract_lt_one x
  exact le_min h1 (by linarith)

lemma nd_add_int (x : ℝ) (m : ℤ) : nd (x + m) = nd x := by
  unfold nd; rw [Int.fract_add_intCast]

lemma nd_int_add (x : ℝ) (m : ℤ) : nd (m + x) = nd x := by
  rw [add_comm]; exact nd_add_int x m

lemma nd_neg (x : ℝ) : nd (-x) = nd x := by
  unfold nd
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h]
    rw [min_comm]; ring_nf

/-- `‖x‖ ≤ |x - m|` for every integer `m`. -/
lemma nd_le_abs_sub (x : ℝ) (m : ℤ) : nd x ≤ |x - m| := by
  unfold nd
  have hf : Int.fract x = x - ⌊x⌋ := rfl
  rcases le_or_gt m ⌊x⌋ with hm | hm
  · have : (m : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hm
    calc min (Int.fract x) (1 - Int.fract x) ≤ Int.fract x := min_le_left _ _
      _ ≤ |x - m| := by rw [hf]; rw [abs_of_nonneg (by linarith [Int.floor_le x])]; linarith
  · have : (⌊x⌋ : ℝ) + 1 ≤ m := by exact_mod_cast hm
    calc min (Int.fract x) (1 - Int.fract x) ≤ 1 - Int.fract x := min_le_right _ _
      _ ≤ |x - m| := by
        rw [hf, abs_sub_comm, abs_of_nonneg (by linarith [Int.lt_floor_add_one x])]; linarith

/-- If `x` is within `1/2` of the integer `m`, then `‖x‖ = |x - m|`. -/
lemma nd_eq_of_abs_le_half (x : ℝ) (m : ℤ) (h : |x - m| ≤ 1 / 2) : nd x = |x - m| := by
  apply le_antisymm (nd_le_abs_sub x m)
  unfold nd
  rw [abs_le] at h
  rcases le_or_gt (m : ℝ) x with hx | hx
  · -- floor x = m (or x - m = 1/2 < 1)
    have hfl : ⌊x⌋ = m := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    have hf : Int.fract x = x - m := by rw [Int.fract, hfl]
    rw [hf, abs_of_nonneg (by linarith)]
    exact le_min le_rfl (by linarith)
  · have hfl : ⌊x⌋ = m - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hf : Int.fract x = x - (m - 1) := by rw [Int.fract, hfl]; push_cast; ring
    rw [hf, abs_of_neg (by linarith)]
    exact le_min (by linarith) (by linarith)

/-! ### Definition 1.1 -/

/-- Speed `v` is lonely at time `t` (with `n` runners): `‖t v‖ ≥ 1/n`. -/
def Lonely (n v : ℕ) (t : ℝ) : Prop := (1 : ℝ) / n ≤ nd (t * v)

/-- `t` is a lonely time of the speed set `V`. -/
def LonelyTime (n : ℕ) (V : Finset ℕ) (t : ℝ) : Prop := ∀ v ∈ V, Lonely n v t

/-! ### Lemma 2.2: symmetry and `T(V) ≤ 1/2` -/

theorem lonely_one_sub {n v : ℕ} {t : ℝ} : Lonely n v (1 - t) ↔ Lonely n v t := by
  unfold Lonely
  have : (1 - t) * (v : ℝ) = -(t * v) + ((v : ℤ) : ℝ) := by push_cast; ring
  rw [this, nd_add_int, nd_neg]

theorem lonelyTime_one_sub {n : ℕ} {V : Finset ℕ} {t : ℝ} :
    LonelyTime n V (1 - t) ↔ LonelyTime n V t := by
  unfold LonelyTime
  exact forall₂_congr fun v _ => lonely_one_sub

/-- If `V` has a lonely time in `(0,1)`, it has one in `(0, 1/2]`. -/
theorem exists_lonely_le_half {n : ℕ} {V : Finset ℕ}
    (h : ∃ t, 0 < t ∧ t < 1 ∧ LonelyTime n V t) :
    ∃ t, 0 < t ∧ t ≤ 1 / 2 ∧ LonelyTime n V t := by
  obtain ⟨t, h0, h1, ht⟩ := h
  rcases le_or_gt t (1 / 2) with hle | hgt
  · exact ⟨t, h0, hle, ht⟩
  · exact ⟨1 - t, by linarith, by linarith, lonelyTime_one_sub.mpr ht⟩

/-! ### Lemma 3.4: a multiple of `n` is needed to get past time `1/n` -/

theorem lonely_one_div_n {n v : ℕ} (hn : 0 < n) (hv : ¬ n ∣ v) : Lonely n v (1 / n) := by
  unfold Lonely
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set r := v % n with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => hv (Nat.dvd_of_mod_eq_zero h))
  have hrn : r < n := Nat.mod_lt v hn
  set q := v / n with hq
  have hc : (v : ℝ) = (n : ℝ) * (q : ℝ) + r := by
    have := Nat.div_add_mod v n
    exact_mod_cast this.symm
  have hdecomp : (1 / (n : ℝ)) * v = (r : ℝ) / n + ((q : ℤ) : ℝ) := by
    rw [Int.cast_natCast, hc]; field_simp; ring
  rw [hdecomp, nd_add_int]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hr2 : (r : ℝ) + 1 ≤ n := by exact_mod_cast hrn
  have hlt : (r : ℝ) / n < 1 := by rw [div_lt_one hnR]; linarith
  have hge : (0 : ℝ) ≤ r / n := by positivity
  unfold nd
  rw [Int.fract_eq_self.mpr ⟨hge, hlt⟩]
  apply le_min
  · exact div_le_div_of_nonneg_right hr1 hnR.le
  · rw [le_sub_iff_add_le, ← add_div, div_le_one hnR]; linarith

/-- Lemma 3.4: if no speed is a multiple of `n`, then `1/n` is a lonely time. -/
theorem lonelyTime_one_div_n {n : ℕ} {V : Finset ℕ} (hn : 0 < n)
    (h : ∀ v ∈ V, ¬ n ∣ v) : LonelyTime n V (1 / n) :=
  fun v hv => lonely_one_div_n hn (h v hv)

/-! ### Theorem 4.1: even speeds -/

/-- An even speed `e` is not lonely within `1/(n e)` of `1/2`. -/
theorem not_lonely_near_half {n e : ℕ} (hn : 0 < n) (he : 0 < e) (heven : Even e) {t : ℝ}
    (ht : |t - 1 / 2| < 1 / ((n : ℝ) * e)) : ¬ Lonely n e t := by
  unfold Lonely
  obtain ⟨l, hl⟩ := heven
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  intro hlon
  have h1 : nd (t * e) ≤ |t * e - ((l : ℤ) : ℝ)| := nd_le_abs_sub _ _
  have hle : (e : ℝ) = 2 * l := by rw [hl]; push_cast; ring
  have h2 : |t * e - ((l : ℤ) : ℝ)| = e * |t - 1 / 2| := by
    push_cast
    rw [show t * (e : ℝ) - l = e * (t - 1 / 2) by rw [hle]; ring, abs_mul, abs_of_pos heR]
  have h3 : (e : ℝ) * |t - 1 / 2| < 1 / n := by
    calc (e : ℝ) * |t - 1 / 2| < e * (1 / ((n : ℝ) * e)) := by
          exact mul_lt_mul_of_pos_left ht heR
      _ = 1 / n := by field_simp
  linarith

/-- Theorem 4.1: a set with a lonely time in `(0,1)` and an even speed `e`
has a lonely time in `(0, 1/2 - 1/(n e)]`; hence `T(V) ≤ 1/2 - 1/(n e)`. -/
theorem even_speed_bound {n e : ℕ} {V : Finset ℕ} (hn : 0 < n) (he : 0 < e) (heven : Even e)
    (heV : e ∈ V) (h : ∃ t, 0 < t ∧ t < 1 ∧ LonelyTime n V t) :
    ∃ t, 0 < t ∧ t ≤ 1 / 2 - 1 / ((n : ℝ) * e) ∧ LonelyTime n V t := by
  obtain ⟨t, h0, hhalf, ht⟩ := exists_lonely_le_half h
  refine ⟨t, h0, ?_, ht⟩
  by_contra hcon
  have hcon := lt_of_not_ge hcon
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) * e) := by positivity
  have : |t - 1 / 2| < 1 / ((n : ℝ) * e) := by
    rw [abs_lt]; constructor <;> linarith
  exact not_lonely_near_half hn he heven this (ht e heV)

/-- Corollary 4.2: a set containing speed `2` (with a lonely time) has a lonely time
in `(0, 1/2 - 1/(2n)]`. -/
theorem speed_two_bound {n : ℕ} {V : Finset ℕ} (hn : 0 < n) (h2 : 2 ∈ V)
    (h : ∃ t, 0 < t ∧ t < 1 ∧ LonelyTime n V t) :
    ∃ t, 0 < t ∧ t ≤ 1 / 2 - 1 / (2 * (n : ℝ)) ∧ LonelyTime n V t := by
  obtain ⟨t, h0, hle, ht⟩ := even_speed_bound hn (by norm_num) even_two h2 h
  refine ⟨t, h0, ?_, ht⟩
  have : (1 : ℝ) / ((n : ℝ) * ((2 : ℕ) : ℝ)) = 1 / (2 * n) := by push_cast; ring
  linarith [this]

end LonelyRunner
