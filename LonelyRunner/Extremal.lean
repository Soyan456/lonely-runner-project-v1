/-
  Part 3: the extremal sets of Theorem 3.5 and the lower bound τ(n) ≥ F(n) (Corollary 3.6).

  For odd n ≥ 5 the set S' ∪ {n}, and for even n ≥ 6 the set S' ∪ {n(n-1)}, has a lonely time at
  F(n) and none in (0, F(n)); so its first lonely time is exactly F(n).
-/
import LonelyRunner.GapLemma

namespace LonelyRunner

/-- `F(n)` for odd `n`. -/
noncomputable def Fodd (n : ℕ) : ℝ := 1 / 2 - ((n : ℝ) - 2) / (2 * (n : ℝ) ^ 2)
/-- `F(n)` for even `n`. -/
noncomputable def Feven (n : ℕ) : ℝ :=
  1 / 2 - ((n : ℝ) ^ 2 / 2 - n - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))

lemma lonely_of_dist {n v : ℕ} {t : ℝ} (K : ℤ) (h1 : |t * v - K| ≤ 1 / 2)
    (h2 : (1 : ℝ) / n ≤ |t * v - K|) : Lonely n v t := by
  unfold Lonely; rw [nd_eq_of_abs_le_half _ K h1]; exact h2

lemma not_lonely_of_dist {n v : ℕ} {t : ℝ} (K : ℤ) (h : |t * v - K| < (1 : ℝ) / n) :
    ¬ Lonely n v t := by
  unfold Lonely; intro hl; linarith [nd_le_abs_sub (t * v) K]

lemma one_mem_Sprime {n : ℕ} (hn : 3 ≤ n) : 1 ∈ Sprime n := mem_Sprime.mpr ⟨le_rfl, by omega, by omega⟩

/-- Times below `1/n` are never lonely when speed `1` is present. -/
lemma not_lonely_small {n : ℕ} (_hn : 0 < n) {t : ℝ} (h0 : 0 < t) (ht : t < 1 / (n : ℝ)) :
    ¬ Lonely n 1 t := by
  apply not_lonely_of_dist 0
  simp only [Nat.cast_one, mul_one, Int.cast_zero, sub_zero]
  rw [abs_of_pos h0]; exact ht

/-- Multiples of `1/n` are never lonely for a speed that is a multiple of `n`. -/
lemma not_lonely_multiple {n c : ℕ} (hn : 0 < n) (j : ℤ) :
    ¬ Lonely n (n * c) ((j : ℝ) / n) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply not_lonely_of_dist (j * c)
  have : (j : ℝ) / n * ((n * c : ℕ) : ℝ) - ((j * c : ℤ) : ℝ) = 0 := by
    push_cast; field_simp; ring
  rw [this, abs_zero]; positivity

/-- Every speed of `S'` sorts into: even `2l` with `2 ≤ l`, or odd `2l+1`; and is at most `n-1`. -/
lemma Sprime_cases {n v : ℕ} (hv : v ∈ Sprime n) :
    (∃ l : ℕ, v = 2 * l ∧ 2 ≤ l) ∨ (∃ l : ℕ, v = 2 * l + 1) := by
  obtain ⟨h1, -, h3⟩ := mem_Sprime.mp hv
  rcases Nat.even_or_odd v with ⟨l, hl⟩ | ⟨l, hl⟩
  · left; exact ⟨l, by omega, by omega⟩
  · right; exact ⟨l, hl⟩

/-! ### Odd `n` -/

theorem extremal_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    LonelyTime n (insert n (Sprime n)) (Fodd n) ∧
    ∀ t : ℝ, 0 < t → t < Fodd n → ¬ LonelyTime n (insert n (Sprime n)) t := by
  obtain ⟨m, hm⟩ := hodd
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnm : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  -- ε = (n-2)/(2n²), F = 1/2 - ε
  set ε : ℝ := ((n : ℝ) - 2) / (2 * (n : ℝ) ^ 2) with hε
  have hF : Fodd n = 1 / 2 - ε := rfl
  have hεpos : 0 < ε := by rw [hε]; apply div_pos <;> nlinarith
  have hεn : (n : ℝ) * ε = 1 / 2 - 1 / n := by rw [hε]; field_simp
  constructor
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · -- speed n sits at m + 1/n
      apply lonely_of_dist m
      · have : Fodd v * (v : ℝ) - (m : ℤ) = 1 / v := by
          rw [hF, sub_mul, mul_comm ε, hεn]; push_cast; rw [hnm]; field_simp; ring
        rw [this, abs_of_pos (by positivity)]
        rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
      · have : Fodd v * (v : ℝ) - (m : ℤ) = 1 / v := by
          rw [hF, sub_mul, mul_comm ε, hεn]; push_cast; rw [hnm]; field_simp; ring
        rw [this, abs_of_pos (by positivity)]
    · obtain ⟨-, hvle, -⟩ := mem_Sprime.mp hvS
      have hvR : (v : ℝ) ≤ n - 1 := by
        have : v + 1 ≤ n := by omega
        have : (v : ℝ) + 1 ≤ n := by exact_mod_cast this
        linarith
      rcases Sprime_cases hvS with ⟨l, rfl, hl⟩ | ⟨l, rfl⟩
      · -- even speed 2l: distance 2lε from l
        have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
        have hx : Fodd (n) * ((2 * l : ℕ) : ℝ) - ((l : ℤ) : ℝ) = -(2 * l * ε) := by
          rw [hF]; push_cast; ring
        have h2le : 2 * (l : ℝ) ≤ n - 1 := by push_cast at hvR; linarith
        apply lonely_of_dist l
        · rw [hx, abs_neg, abs_of_nonneg (by positivity)]
          -- 2lε ≤ (n-1)ε < nε = 1/2 - 1/n
          have : 2 * (l : ℝ) * ε ≤ (n - 1) * ε := by nlinarith
          have : ((n : ℝ) - 1) * ε ≤ n * ε := by nlinarith
          have : (0 : ℝ) < 1 / n := by positivity
          linarith
        · rw [hx, abs_neg, abs_of_nonneg (by positivity)]
          -- 1/n ≤ 2lε ⟸ 4ε ≥ 1/n ⟸ 4(n-2) ≥ 2n
          have h4 : (1 : ℝ) / n ≤ 4 * ε := by
            rw [hε, div_le_iff₀ hn0]; field_simp; nlinarith
          nlinarith
      · -- odd speed 2l+1: distance 1/2 - (2l+1)ε from l
        have hx : Fodd n * ((2 * l + 1 : ℕ) : ℝ) - ((l : ℤ) : ℝ) = 1 / 2 - (2 * l + 1) * ε := by
          rw [hF]; push_cast; ring
        push_cast at hvR
        have hb : (2 * (l : ℝ) + 1) * ε ≤ ((n : ℝ) - 1) * ε := by nlinarith
        have hc : ((n : ℝ) - 1) * ε ≤ n * ε := by nlinarith
        have : (0 : ℝ) < 1 / n := by positivity
        have hnonneg : 0 ≤ 1 / 2 - (2 * (l : ℝ) + 1) * ε := by linarith
        apply lonely_of_dist l
        · rw [hx, abs_of_nonneg hnonneg]; nlinarith [hεpos]
        · rw [hx, abs_of_nonneg hnonneg]; linarith
  · intro t h0 htF hlon
    have hFle : Fodd n ≤ 1 / 2 := by rw [hF]; linarith
    have hS : LonelyTime n (Sprime n) t := fun v hv => hlon v (Finset.mem_insert_of_mem hv)
    by_cases hsmall : t < 1 / (n : ℝ)
    · exact not_lonely_small (by omega) h0 hsmall (hS 1 (one_mem_Sprime (by omega)))
    have ht1 : 1 / (n : ℝ) ≤ t := le_of_not_gt hsmall
    rcases gap_lemma (by omega) ht1 (by linarith) hS with ⟨j, hj⟩ | hnear
    · have := hlon n (Finset.mem_insert_self _ _)
      rw [hj] at this
      have h := not_lonely_multiple (n := n) (c := 1) (by omega) j
      rw [mul_one] at h
      exact h this
    · -- t ∈ (1/2 - 1/(2n), F): speed n is within 1/n of m
      apply not_lonely_of_dist (n := n) (v := n) (t := t) m _ (hlon n (Finset.mem_insert_self _ _))
      have hlo : (m : ℝ) < t * n := by
        have : 1 / 2 - 1 / (2 * (n : ℝ)) = (m : ℝ) / n := by rw [hnm]; field_simp; ring
        rw [this, div_lt_iff₀ hn0] at hnear; linarith
      have hhi : t * n < (m : ℝ) + 1 / n := by
        have : Fodd n * n = (m : ℝ) + 1 / n := by
          rw [hF, sub_mul, mul_comm ε, hεn, hnm]; field_simp; ring
        nlinarith
      push_cast
      rw [abs_of_pos (by linarith)]; linarith

/-! ### Even `n` -/

theorem extremal_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    LonelyTime n (insert (n * (n - 1)) (Sprime n)) (Feven n) ∧
    ∀ t : ℝ, 0 < t → t < Feven n → ¬ LonelyTime n (insert (n * (n - 1)) (Sprime n)) t := by
  obtain ⟨m, hm⟩ := heven
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnm : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
  have hwR : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * (n - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  set ε : ℝ := ((n : ℝ) ^ 2 / 2 - n - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) with hε
  have hF : Feven n = 1 / 2 - ε := rfl
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hεpos : 0 < ε := by rw [hε]; apply div_pos <;> nlinarith
  -- n(n-1) ε = m - 1 - 1/n
  have hεw0 : (n : ℝ) * (n - 1) * ε = (n : ℝ) / 2 - 1 - 1 / n := by
    rw [hε]; field_simp
  have hεw : (n : ℝ) * (n - 1) * ε = m - 1 - 1 / n := by
    rw [hεw0, hnm]; ring
  -- K = m(n-2) + 1 : the integer near (n(n-1)) t
  set K : ℤ := (m : ℤ) * ((n : ℤ) - 2) + 1 with hK
  have hKR : (K : ℝ) = m * ((n : ℝ) - 2) + 1 := by rw [hK]; push_cast; ring
  constructor
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · apply lonely_of_dist K
      · have : Feven n * ((n * (n - 1) : ℕ) : ℝ) - K = 1 / n := by
          rw [hwR, hF, hKR]
          have : (1 / 2 - ε) * ((n : ℝ) * (n - 1)) = n * (n - 1) / 2 - (n * (n - 1) * ε) := by ring
          rw [this, hεw, hnm]; field_simp; ring
        rw [this, abs_of_pos (by positivity), div_le_div_iff₀ hn0 (by norm_num)]; linarith
      · have : Feven n * ((n * (n - 1) : ℕ) : ℝ) - K = 1 / n := by
          rw [hwR, hF, hKR]
          have : (1 / 2 - ε) * ((n : ℝ) * (n - 1)) = n * (n - 1) / 2 - (n * (n - 1) * ε) := by ring
          rw [this, hεw, hnm]; field_simp; ring
        rw [this, abs_of_pos (by positivity)]
    · obtain ⟨-, hvle, -⟩ := mem_Sprime.mp hvS
      have hvR : (v : ℝ) ≤ n - 1 := by
        have : v + 1 ≤ n := by omega
        have : (v : ℝ) + 1 ≤ n := by exact_mod_cast this
        linarith
      -- (n-1) ε = 1/2 - 1/n - 1/n^2·(something ≥ 0): we only need (n-1)ε ≤ 1/2 - 1/n
      have hkey : ((n : ℝ) - 1) * ε ≤ 1 / 2 - 1 / n := by
        rw [hε]; field_simp; nlinarith
      have h4 : (1 : ℝ) / n ≤ 4 * ε := by
        rw [hε, div_le_iff₀ hn0]; field_simp; nlinarith
      have : (0 : ℝ) < 1 / n := by positivity
      rcases Sprime_cases hvS with ⟨l, rfl, hl⟩ | ⟨l, rfl⟩
      · have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
        have hx : Feven n * ((2 * l : ℕ) : ℝ) - ((l : ℤ) : ℝ) = -(2 * l * ε) := by
          rw [hF]; push_cast; ring
        push_cast at hvR
        apply lonely_of_dist l
        · rw [hx, abs_neg, abs_of_nonneg (by positivity)]; nlinarith
        · rw [hx, abs_neg, abs_of_nonneg (by positivity)]; nlinarith
      · have hx : Feven n * ((2 * l + 1 : ℕ) : ℝ) - ((l : ℤ) : ℝ) = 1 / 2 - (2 * l + 1) * ε := by
          rw [hF]; push_cast; ring
        push_cast at hvR
        have hb : (2 * (l : ℝ) + 1) * ε ≤ ((n : ℝ) - 1) * ε := by nlinarith
        have hnonneg : 0 ≤ 1 / 2 - (2 * (l : ℝ) + 1) * ε := by linarith
        apply lonely_of_dist l
        · rw [hx, abs_of_nonneg hnonneg]; nlinarith [hεpos]
        · rw [hx, abs_of_nonneg hnonneg]; linarith
  · intro t h0 htF hlon
    have hFle : Feven n ≤ 1 / 2 := by rw [hF]; linarith
    have hS : LonelyTime n (Sprime n) t := fun v hv => hlon v (Finset.mem_insert_of_mem hv)
    have hw := hlon (n * (n - 1)) (Finset.mem_insert_self _ _)
    by_cases hsmall : t < 1 / (n : ℝ)
    · exact not_lonely_small (by omega) h0 hsmall (hS 1 (one_mem_Sprime (by omega)))
    have ht1 : 1 / (n : ℝ) ≤ t := le_of_not_gt hsmall
    rcases gap_lemma (by omega) ht1 (by linarith) hS with ⟨j, hj⟩ | hnear
    · rw [hj] at hw; exact not_lonely_multiple (by omega) j hw
    · -- E = (n-2)/(2n(n-1)); split on t ≥ 1/2 - E
      set E : ℝ := ((n : ℝ) - 2) / (2 * n * ((n : ℝ) - 1)) with hE
      by_cases hbig : 1 / 2 - E ≤ t
      · -- speed n(n-1) is within 1/n of K
        apply not_lonely_of_dist K _ hw
        rw [hwR, hKR]
        have hEw0 : (n : ℝ) * (n - 1) * E = (n : ℝ) / 2 - 1 := by rw [hE]; field_simp
        have hEw : (n : ℝ) * (n - 1) * E = m - 1 := by rw [hEw0, hnm]; ring
        have hlo : (m : ℝ) * ((n : ℝ) - 2) + 1 ≤ t * ((n : ℝ) * (n - 1)) := by
          have : t * ((n : ℝ) * (n - 1)) = n * (n - 1) / 2 - n * (n - 1) * (1 / 2 - t) := by ring
          have h' : (n : ℝ) * (n - 1) * (1 / 2 - t) ≤ n * (n - 1) * E := by
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          rw [this]; rw [hEw] at h'; rw [hnm] at h' ⊢; nlinarith
        have hhi : t * ((n : ℝ) * (n - 1)) < (m : ℝ) * ((n : ℝ) - 2) + 1 + 1 / n := by
          have : t * ((n : ℝ) * (n - 1)) = n * (n - 1) / 2 - n * (n - 1) * (1 / 2 - t) := by ring
          have h' : (n : ℝ) * (n - 1) * ε < n * (n - 1) * (1 / 2 - t) := by
            apply mul_lt_mul_of_pos_left (by rw [hF] at htF; linarith) (by positivity)
          rw [this]; rw [hεw] at h'; rw [hnm] at h' ⊢; nlinarith
        rw [abs_of_nonneg (by linarith)]; linarith
      · -- speed n-1 (odd, in S') is within 1/n of m-1
        have hlt : t < 1 / 2 - E := lt_of_not_ge hbig
        have hmem : n - 1 ∈ Sprime n := mem_Sprime.mpr ⟨by omega, le_rfl, by omega⟩
        apply not_lonely_of_dist ((m : ℤ) - 1) _ (hS (n - 1) hmem)
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        have hx : t * ((n : ℝ) - 1) - ((m : ℝ) - 1) = 1 / 2 - ((n : ℝ) - 1) * (1 / 2 - t) := by
          rw [hnm]; ring
        rw [hx]
        have hup : ((n : ℝ) - 1) * (1 / 2 - t) < (n - 1) * (1 / (2 * n)) := by
          apply mul_lt_mul_of_pos_left (by linarith) hn1
        have hdown : ((n : ℝ) - 1) * E < ((n : ℝ) - 1) * (1 / 2 - t) := by
          apply mul_lt_mul_of_pos_left (by linarith) hn1
        have hE1 : ((n : ℝ) - 1) * E = 1 / 2 - 1 / n := by rw [hE]; field_simp
        have hE2 : ((n : ℝ) - 1) * (1 / (2 * n)) < 1 / 2 := by
          rw [show ((n : ℝ) - 1) * (1 / (2 * n)) = 1 / 2 - 1 / (2 * n) by field_simp]
          have : (0 : ℝ) < 1 / (2 * n) := by positivity
          linarith
        rw [abs_of_pos (by linarith)]; linarith

/-! ### The lower bound `τ(n) ≥ F(n)` (Corollary 3.6) -/

lemma Sprime_card {n : ℕ} (hn : 3 ≤ n) : (Sprime n).card = n - 2 := by
  unfold Sprime
  rw [Finset.card_erase_of_mem (by simp [Finset.mem_Icc]; omega), Nat.card_Icc]; omega

lemma not_mem_Sprime_of_ge {n w : ℕ} (hw : n ≤ w) : w ∉ Sprime n := by
  intro h; obtain ⟨h1, h2, -⟩ := mem_Sprime.mp h; omega

/-- **Corollary 3.6 (odd n).** There is a set of `n - 1` distinct positive speeds whose first
lonely time is exactly `F(n)`; hence `τ(n) ≥ F(n)`. -/
theorem lower_bound_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    ∃ V : Finset ℕ, V.card = n - 1 ∧ (∀ v ∈ V, 0 < v) ∧ LonelyTime n V (Fodd n) ∧
      ∀ t : ℝ, 0 < t → t < Fodd n → ¬ LonelyTime n V t := by
  refine ⟨insert n (Sprime n), ?_, ?_, (extremal_odd hn hodd).1, (extremal_odd hn hodd).2⟩
  · rw [Finset.card_insert_of_notMem (not_mem_Sprime_of_ge le_rfl), Sprime_card (by omega)]; omega
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · omega
    · exact (mem_Sprime.mp h).1

/-- **Corollary 3.6 (even n).** -/
theorem lower_bound_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    ∃ V : Finset ℕ, V.card = n - 1 ∧ (∀ v ∈ V, 0 < v) ∧ LonelyTime n V (Feven n) ∧
      ∀ t : ℝ, 0 < t → t < Feven n → ¬ LonelyTime n V t := by
  refine ⟨insert (n * (n - 1)) (Sprime n), ?_, ?_,
    (extremal_even hn heven).1, (extremal_even hn heven).2⟩
  · rw [Finset.card_insert_of_notMem (not_mem_Sprime_of_ge (Nat.le_mul_of_pos_right n (by omega))), Sprime_card (by omega)]
    omega
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact Nat.mul_pos (by omega) (by omega)
    · exact (mem_Sprime.mp h).1

/-- `F(n) > 1/2 - 1/(2n)` (odd case). -/
theorem Fodd_gt {n : ℕ} (hn : 3 ≤ n) : 1 / 2 - 1 / (2 * (n : ℝ)) < Fodd n := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Fodd
  have : ((n : ℝ) - 2) / (2 * (n : ℝ) ^ 2) < 1 / (2 * n) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

/-- `F(n) > 1/2 - 1/(2n)` (even case). -/
theorem Feven_gt {n : ℕ} (hn : 4 ≤ n) : 1 / 2 - 1 / (2 * (n : ℝ)) < Feven n := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Feven
  have : ((n : ℝ) ^ 2 / 2 - n - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) < 1 / (2 * n) := by
    rw [div_lt_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
  linarith

/-- **Corollary 4.2 + Corollary 3.6.** A set containing speed 2 (with a lonely time) has a lonely
time strictly below `F(n)`, so it never beats the extremal sets. -/
theorem speed_two_below_Fodd {n : ℕ} {V : Finset ℕ} (hn : 3 ≤ n) (h2 : 2 ∈ V)
    (h : ∃ t, 0 < t ∧ t < 1 ∧ LonelyTime n V t) :
    ∃ t, 0 < t ∧ t < Fodd n ∧ LonelyTime n V t := by
  obtain ⟨t, h0, hle, ht⟩ := speed_two_bound (by omega) h2 h
  exact ⟨t, h0, lt_of_le_of_lt hle (Fodd_gt hn), ht⟩

theorem speed_two_below_Feven {n : ℕ} {V : Finset ℕ} (hn : 4 ≤ n) (h2 : 2 ∈ V)
    (h : ∃ t, 0 < t ∧ t < 1 ∧ LonelyTime n V t) :
    ∃ t, 0 < t ∧ t < Feven n ∧ LonelyTime n V t := by
  obtain ⟨t, h0, hle, ht⟩ := speed_two_bound (by omega) h2 h
  exact ⟨t, h0, lt_of_le_of_lt hle (Feven_gt hn), ht⟩

/-- Sanity check of the values quoted for 19 and 20 runners. -/
example : Fodd 19 = 172 / 361 := by unfold Fodd; norm_num
example : Feven 20 = 3621 / 7600 := by unfold Feven; norm_num

end LonelyRunner
