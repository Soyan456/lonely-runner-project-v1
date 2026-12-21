/-
  Part 4: Theorem 3.5 — no replacement of speed 2 beats F(n), and only w = n (odd n) or
  w = n(n-1) (even n) reaches it.

  For every w ∉ S' we exhibit a lonely time t ≤ F(n) of S' ∪ {w}, with t < F(n) unless w is the
  extremal speed.  Together with `extremal_odd` / `extremal_even` this is Theorem 3.5.
-/
import LonelyRunner.Extremal
import Mathlib.RingTheory.Coprime.Basic

namespace LonelyRunner

/-- If `N ∤ a` then `‖a / N‖ ≥ 1/N`. -/
lemma nd_int_div_ge {N : ℕ} (hN : 0 < N) {a : ℤ} (ha : ¬ (N : ℤ) ∣ a) :
    (1 : ℝ) / N ≤ nd ((a : ℝ) / N) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set r := a % (N : ℤ) with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
  have hrN : r < N := Int.emod_lt_of_pos _ (by exact_mod_cast hN)
  have hrne : r ≠ 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show (1 : ℤ) ≤ r by omega)
  have hr2 : (r : ℝ) + 1 ≤ N := by exact_mod_cast (show r + 1 ≤ (N : ℤ) by omega)
  have hdec : (a : ℝ) / N = (r : ℝ) / N + ((a / (N : ℤ) : ℤ) : ℝ) := by
    have h := Int.emod_add_mul_ediv a (N : ℤ)
    have h' : (a : ℝ) = r + N * ((a / (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast h.symm
    rw [h']; field_simp
  rw [hdec, nd_add_int]
  unfold nd
  have hlt : (r : ℝ) / N < 1 := by rw [div_lt_one hNR]; linarith
  rw [Int.fract_eq_self.mpr ⟨by positivity, hlt⟩]
  apply le_min
  · exact div_le_div_of_nonneg_right hr1 hNR.le
  · rw [le_sub_iff_add_le, ← add_div, div_le_one hNR]; linarith

/-- The speeds of `S'` are lonely at `1/2 - ε` when `1/(4n) ≤ ε`, every odd speed `v` of `S'`
has `v ε ≤ 1/2 - 1/n`, and every even speed `v` has `v ε ≤ 1/2`. -/
lemma Sprime_lonely_near_half {n : ℕ} (hn : 5 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (h4 : 1 / (n : ℝ) ≤ 4 * ε)
    (hodd : ∀ l : ℕ, 2 * l + 1 ∈ Sprime n → (2 * (l : ℝ) + 1) * ε ≤ 1 / 2 - 1 / n)
    (heven : ∀ l : ℕ, 2 * l ∈ Sprime n → 2 * (l : ℝ) * ε ≤ 1 / 2) :
    LonelyTime n (Sprime n) (1 / 2 - ε) := by
  intro v hv
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases Sprime_cases hv with ⟨l, rfl, hl⟩ | ⟨l, rfl⟩
  · have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have hx : (1 / 2 - ε) * ((2 * l : ℕ) : ℝ) - ((l : ℤ) : ℝ) = -(2 * l * ε) := by
      push_cast; ring
    have he := heven l hv
    apply lonely_of_dist l
    · rw [hx, abs_neg, abs_of_nonneg (by positivity)]; exact he
    · rw [hx, abs_neg, abs_of_nonneg (by positivity)]; nlinarith
  · have hx : (1 / 2 - ε) * ((2 * l + 1 : ℕ) : ℝ) - ((l : ℤ) : ℝ) = 1 / 2 - (2 * l + 1) * ε := by
      push_cast; ring
    have ho := hodd l hv
    have : (0 : ℝ) < 1 / n := by positivity
    have hnonneg : 0 ≤ 1 / 2 - (2 * (l : ℝ) + 1) * ε := by linarith
    apply lonely_of_dist l
    · rw [hx, abs_of_nonneg hnonneg]; nlinarith
    · rw [hx, abs_of_nonneg hnonneg]; linarith

/-- No element of `S'` is a multiple of `n`. -/
lemma Sprime_not_dvd {n v : ℕ} (hv : v ∈ Sprime n) : ¬ n ∣ v := by
  obtain ⟨h1, h2, -⟩ := mem_Sprime.mp hv
  intro h; have := Nat.le_of_dvd (by omega) h; omega

/-- If `n ∤ w`, then `1/n` is a lonely time of `S' ∪ {w}`. -/
lemma lonely_one_div_n_insert {n w : ℕ} (hn : 1 ≤ n) (hw : ¬ n ∣ w) :
    LonelyTime n (insert w (Sprime n)) (1 / n) := by
  apply lonelyTime_one_div_n (by omega)
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | h
  · exact hw
  · exact Sprime_not_dvd h

/-! ### Odd `n` -/

/-- **Theorem 3.5, odd `n`.** For every speed `w ∉ S'`, the set `S' ∪ {w}` has a lonely time
`t ≤ F(n)`, and `t < F(n)` unless `w = n`. -/
theorem replace2_odd {n w : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (hw : w ∉ Sprime n) (hw0 : 0 < w) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Fodd n ∧ (w ≠ n → t < Fodd n) ∧
      LonelyTime n (insert w (Sprime n)) t := by
  obtain ⟨m, hm⟩ := hodd
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnm : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have hFgt := Fodd_gt (n := n) (by omega)
  by_cases hdvd : n ∣ w
  · obtain ⟨c, rfl⟩ := hdvd
    have hc : 1 ≤ c := Nat.pos_of_ne_zero (by rintro rfl; simp at hw0)
    have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
    set ε : ℝ := 1 / (2 * n) - 1 / ((n : ℝ) ^ 2 * c) with hε
    refine ⟨1 / 2 - ε, ?_, ?_, ?_, ?_⟩
    · have : ε < 1 / 2 := by
        rw [hε]; have : (0 : ℝ) < 1 / ((n : ℝ) ^ 2 * c) := by positivity
        have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      linarith
    · -- 1/2 - ε = 1/2 - 1/(2n) + 1/(n²c) ≤ 1/2 - 1/(2n) + 1/n² = F
      unfold Fodd; rw [hε]
      have : 1 / ((n : ℝ) ^ 2 * c) ≤ 1 / (n : ℝ) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity); nlinarith
      have hF : (1 : ℝ) / 2 - ((n : ℝ) - 2) / (2 * (n : ℝ) ^ 2)
          = 1 / 2 - 1 / (2 * n) + 1 / (n : ℝ) ^ 2 := by field_simp; ring
      rw [hF]; linarith
    · intro hne
      have hc2 : 2 ≤ c := by
        by_contra h; apply hne; have : c = 1 := by omega
        subst this; ring
      have hc2R : (2 : ℝ) ≤ c := by exact_mod_cast hc2
      unfold Fodd; rw [hε]
      have : 1 / ((n : ℝ) ^ 2 * c) < 1 / (n : ℝ) ^ 2 := by
        apply one_div_lt_one_div_of_lt (by positivity); nlinarith
      have hF : (1 : ℝ) / 2 - ((n : ℝ) - 2) / (2 * (n : ℝ) ^ 2)
          = 1 / 2 - 1 / (2 * n) + 1 / (n : ℝ) ^ 2 := by field_simp; ring
      rw [hF]; linarith
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · -- (n c) t = c m + 1/n
        apply lonely_of_dist ((c : ℤ) * m)
        · have : (1 / 2 - ε) * ((n * c : ℕ) : ℝ) - (((c : ℤ) * m : ℤ) : ℝ) = 1 / n := by
            rw [hε]; push_cast; rw [hnm]; field_simp; ring
          rw [this, abs_of_pos (by positivity), div_le_div_iff₀ hn0 (by norm_num)]; linarith
        · have : (1 / 2 - ε) * ((n * c : ℕ) : ℝ) - (((c : ℤ) * m : ℤ) : ℝ) = 1 / n := by
            rw [hε]; push_cast; rw [hnm]; field_simp; ring
          rw [this, abs_of_pos (by positivity)]
      · refine Sprime_lonely_near_half hn ?_ ?_ ?_ ?_ v hvS
        · rw [hε, sub_nonneg]
          apply one_div_le_one_div_of_le (by positivity); nlinarith
        · rw [hε, div_le_iff₀ hn0]; field_simp; nlinarith
        · intro l hl
          obtain ⟨-, hle, -⟩ := mem_Sprime.mp hl
          -- odd speed ≤ n - 2 since n is odd
          have hle2 : 2 * l + 1 ≤ n - 2 := by omega
          have hlR : 2 * (l : ℝ) + 1 ≤ n - 2 := by
            have : 2 * l + 1 + 2 ≤ n := by omega
            have : (2 * l + 1 + 2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast this
            push_cast at this; linarith
          have hεle : ε ≤ 1 / (2 * n) := by
            rw [hε]; have : (0 : ℝ) < 1 / ((n : ℝ) ^ 2 * c) := by positivity
            linarith
          have hεnn : 0 ≤ ε := by
            rw [hε, sub_nonneg]; apply one_div_le_one_div_of_le (by positivity); nlinarith
          calc (2 * (l : ℝ) + 1) * ε ≤ (n - 2) * (1 / (2 * n)) := by
                apply mul_le_mul hlR hεle hεnn (by linarith)
            _ = 1 / 2 - 1 / n := by field_simp
        · intro l hl
          obtain ⟨-, hle, -⟩ := mem_Sprime.mp hl
          have hlR : 2 * (l : ℝ) ≤ n := by
            have : (2 * l : ℕ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * l ≤ n)
            push_cast at this; linarith
          have hεle : ε ≤ 1 / (2 * n) := by
            rw [hε]; have : (0 : ℝ) < 1 / ((n : ℝ) ^ 2 * c) := by positivity
            linarith
          have hεnn : 0 ≤ ε := by
            rw [hε, sub_nonneg]; apply one_div_le_one_div_of_le (by positivity); nlinarith
          calc 2 * (l : ℝ) * ε ≤ n * (1 / (2 * n)) := mul_le_mul hlR hεle hεnn (by linarith)
            _ = 1 / 2 := by field_simp
  · refine ⟨1 / n, by positivity, ?_, fun _ => ?_, lonely_one_div_n_insert (by omega) hdvd⟩
    · have : (1 : ℝ) / n < 1 / 2 - 1 / (2 * n) := by
        rw [show (1 : ℝ) / 2 - 1 / (2 * n) = (n - 1) / (2 * n) by field_simp]
        rw [div_lt_div_iff₀ hn0 (by positivity)]; nlinarith
      linarith
    · have : (1 : ℝ) / n < 1 / 2 - 1 / (2 * n) := by
        rw [show (1 : ℝ) / 2 - 1 / (2 * n) = (n - 1) / (2 * n) by field_simp]
        rw [div_lt_div_iff₀ hn0 (by positivity)]; nlinarith
      linarith

/-! ### Even `n` -/

/-- **Theorem 3.5, even `n`.** For every speed `w ∉ S'`, the set `S' ∪ {w}` has a lonely time
`t ≤ F(n)`, and `t < F(n)` unless `w = n(n-1)`. -/
theorem replace2_even {n w : ℕ} (hn : 6 ≤ n) (heven : Even n) (hw : w ∉ Sprime n) (hw0 : 0 < w) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Feven n ∧ (w ≠ n * (n - 1) → t < Feven n) ∧
      LonelyTime n (insert w (Sprime n)) t := by
  obtain ⟨m, hm⟩ := heven
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnm : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
  have hFgt := Feven_gt (n := n) (by omega)
  set E : ℝ := ((n : ℝ) - 2) / (2 * n * ((n : ℝ) - 1)) with hE
  have hFE : Feven n = 1 / 2 - E + 1 / ((n : ℝ) ^ 2 * (n - 1)) := by
    unfold Feven; rw [hE]; field_simp; ring
  have hEpos : 0 < E := by rw [hE]; apply div_pos <;> nlinarith
  -- S' is lonely at 1/2 - ε whenever 1/(4n) ≤ ε ≤ E
  have hS : ∀ ε : ℝ, 1 / (4 * (n : ℝ)) ≤ ε → ε ≤ E → LonelyTime n (Sprime n) (1 / 2 - ε) := by
    intro ε hlo hhi
    have hε0 : 0 ≤ ε := le_trans (by positivity) hlo
    refine Sprime_lonely_near_half (by omega) hε0 ?_ ?_ ?_
    · have : 1 / (n : ℝ) = 4 * (1 / (4 * n)) := by field_simp
      linarith
    · intro l hl
      obtain ⟨-, hle, -⟩ := mem_Sprime.mp hl
      have hlR : 2 * (l : ℝ) + 1 ≤ n - 1 := by
        have : (2 * l + 1 + 1 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * l + 1 + 1 ≤ n)
        push_cast at this; linarith
      calc (2 * (l : ℝ) + 1) * ε ≤ (n - 1) * E := mul_le_mul hlR hhi hε0 hn1.le
        _ = 1 / 2 - 1 / n := by rw [hE]; field_simp
    · intro l hl
      obtain ⟨-, hle, -⟩ := mem_Sprime.mp hl
      have hlR : 2 * (l : ℝ) ≤ n - 1 := by
        have : (2 * l + 1 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * l + 1 ≤ n)
        push_cast at this; linarith
      have : ((n : ℝ) - 1) * E ≤ 1 / 2 := by
        rw [show ((n : ℝ) - 1) * E = 1 / 2 - 1 / n by rw [hE]; field_simp]
        have : (0 : ℝ) < 1 / n := by positivity
        linarith
      calc 2 * (l : ℝ) * ε ≤ (n - 1) * E := mul_le_mul hlR hhi hε0 hn1.le
        _ ≤ 1 / 2 := this
  have hE4 : 1 / (4 * (n : ℝ)) ≤ E := by
    rw [hE, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) ^ 2 * (n - 1)) := by positivity
  by_cases hdvd : n ∣ w
  · obtain ⟨c, rfl⟩ := hdvd
    have hc : 1 ≤ c := Nat.pos_of_ne_zero (by rintro rfl; simp at hw0)
    have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
    by_cases hdc : (n - 1) ∣ c
    · obtain ⟨d, rfl⟩ := hdc
      have hd : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hn1N : (((n - 1 : ℕ)) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      set δ : ℝ := 1 / ((n : ℝ) ^ 2 * ((n - 1) * d)) with hδ
      have hδle : δ ≤ 1 / ((n : ℝ) ^ 2 * (n - 1)) := by
        rw [hδ]; apply one_div_le_one_div_of_le (by positivity)
        have h := mul_le_mul_of_nonneg_left hdR (le_of_lt (by positivity : (0:ℝ) < (n:ℝ)^2*(n-1)))
        linarith [h]
      have hδpos : 0 < δ := by rw [hδ]; positivity
      refine ⟨1 / 2 - (E - δ), ?_, ?_, ?_, ?_⟩
      · have : E < 1 / 2 := by
          rw [hE, div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      · rw [hFE]; linarith
      · intro hne
        have hd2 : 2 ≤ d := by
          by_contra h; apply hne; have : d = 1 := by omega
          subst this; ring
        have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        have : δ < 1 / ((n : ℝ) ^ 2 * (n - 1)) := by
          rw [hδ]; apply one_div_lt_one_div_of_lt (by positivity)
          have h := mul_le_mul_of_nonneg_left hd2R (le_of_lt (by positivity : (0:ℝ) < (n:ℝ)^2*(n-1)))
          nlinarith [h]
        rw [hFE]; linarith
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · -- w t = integer + 1/n, with integer m(n-1)d - d(m-1)
          apply lonely_of_dist ((m : ℤ) * (((n - 1 : ℕ) : ℤ) * d) - d * (m - 1))
          · have : (1 / 2 - (E - δ)) * ((n * ((n - 1) * d) : ℕ) : ℝ)
                - ((((m : ℤ) * (((n - 1 : ℕ) : ℤ) * d) - d * (m - 1)) : ℤ) : ℝ) = 1 / n := by
              push_cast; rw [hn1N, hδ, hE, show (m : ℝ) = n / 2 by linarith]; field_simp; ring
            rw [this, abs_of_pos (by positivity), div_le_div_iff₀ hn0 (by norm_num)]; linarith
          · have : (1 / 2 - (E - δ)) * ((n * ((n - 1) * d) : ℕ) : ℝ)
                - ((((m : ℤ) * (((n - 1 : ℕ) : ℤ) * d) - d * (m - 1)) : ℤ) : ℝ) = 1 / n := by
              push_cast; rw [hn1N, hδ, hE, show (m : ℝ) = n / 2 by linarith]; field_simp; ring
            rw [this, abs_of_pos (by positivity)]
        · apply hS _ _ (by linarith) v hvS
          have : 1 / (4 * (n : ℝ)) ≤ E - 1 / ((n : ℝ) ^ 2 * (n - 1)) := by
            rw [hE, div_sub_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]
            have key : (0 : ℝ) ≤ ((n : ℝ) ^ 2 - 3 * n - 4) * (2 * (n : ℝ) ^ 2 * (n - 1)) :=
              mul_nonneg (by nlinarith) (by positivity)
            nlinarith [key]
          linarith
    · -- (n-1) ∤ c: the time 1/2 - E works
      refine ⟨1 / 2 - E, ?_, by rw [hFE]; linarith, fun _ => by rw [hFE]; linarith, ?_⟩
      · have : E < 1 / 2 := by rw [hE, div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · -- (n c)(1/2 - E) = m c - c(m-1)/(n-1), and (n-1) ∤ c(m-1) since gcd(m-1, n-1) = 1
        unfold Lonely
        have hm1 : 1 ≤ m := by omega
        have hx : (1 / 2 - E) * ((n * c : ℕ) : ℝ)
            = -(((c * ((m : ℤ) - 1) : ℤ) : ℝ) / ((n - 1 : ℕ) : ℝ)) + (((m * c : ℕ) : ℤ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; rw [hE, hnm]; field_simp; ring
        rw [hx, nd_add_int, nd_neg]
        have hndvd : ¬ (((n - 1 : ℕ) : ℤ)) ∣ (c * ((m : ℤ) - 1)) := by
          intro h
          -- gcd(n-1, m-1) = 1 because n - 1 = 2(m-1) + 1
          have hcop : IsCoprime (((n - 1 : ℕ) : ℤ)) ((m : ℤ) - 1) := by
            refine ⟨1, -2, ?_⟩
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; rw [hm]; push_cast; ring
          have := hcop.dvd_of_dvd_mul_right h
          apply hdc
          exact_mod_cast this
        have hge := nd_int_div_ge (N := n - 1) (by omega) hndvd
        have hlt : (1 : ℝ) / n ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          apply one_div_le_one_div_of_le (by push_cast; linarith); push_cast; linarith
        linarith
      · exact hS E hE4 le_rfl v hvS
  · refine ⟨1 / n, by positivity, ?_, fun _ => ?_, lonely_one_div_n_insert (by omega) hdvd⟩
    · have : (1 : ℝ) / n < 1 / 2 - 1 / (2 * n) := by
        rw [show (1 : ℝ) / 2 - 1 / (2 * n) = (n - 1) / (2 * n) by field_simp]
        rw [div_lt_div_iff₀ hn0 (by positivity)]; nlinarith
      linarith
    · have : (1 : ℝ) / n < 1 / 2 - 1 / (2 * n) := by
        rw [show (1 : ℝ) / 2 - 1 / (2 * n) = (n - 1) / (2 * n) by field_simp]
        rw [div_lt_div_iff₀ hn0 (by positivity)]; nlinarith
      linarith

end LonelyRunner
