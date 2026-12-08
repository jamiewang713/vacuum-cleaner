import Capacity.ExpandingBallMargins

/-! Spatial slack for the macroscopic route. All statements in this file are
deterministic; the clock restrictions are explicit. -/

noncomputable section
namespace Capacity

theorem route_inner_discrepancy_bound {r R b s α : ℝ}
    (hr : 1 ≤ r) (hrR : r ≤ R) (hR : (64 : ℝ) ^ 5 ≤ R)
    (hb : 0 ≤ b) (hbmax : b ≤ 2 * r ^ 2) (hs : 0 ≤ s) (hsmax : s ≤ 2 * R ^ 2)
    (hα : 0 ≤ α) (hαmax : α ≤ 2 / 5) :
    (b + s) ^ α ≤ R / 16 := by
  have hR1 : 1 ≤ R := hr.trans hrR
  have hR0 : 0 ≤ R := by linarith
  have hr2 := pow_le_pow_left₀ (by linarith : 0 ≤ r) hrR 2
  have hbase : b + s ≤ 4 * R ^ 2 := by linarith
  have hbase1 : 1 ≤ 4 * R ^ 2 := by nlinarith [one_le_pow₀ hR1 (n := 2)]
  have hroot : 64 ≤ R ^ (1 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (64 : ℝ) ^ 5)
      hR (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)] at h
    norm_num at h
    exact h
  have hproduct : R ^ (4 / 5 : ℝ) * R ^ (1 / 5 : ℝ) = R := by
    rw [← Real.rpow_add (by linarith : 0 < R)]
    norm_num
  have hmargin := mul_le_mul_of_nonneg_left hroot
    (Real.rpow_nonneg hR0 (4 / 5 : ℝ))
  rw [hproduct] at hmargin
  calc
    _ ≤ (4 * R ^ 2) ^ α := Real.rpow_le_rpow (by positivity) hbase hα
    _ ≤ (4 * R ^ 2) ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 hαmax
    _ = (4 : ℝ) ^ (2 / 5 : ℝ) * R ^ (4 / 5 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg R),
        ← Real.rpow_natCast, ← Real.rpow_mul hR0]
      norm_num
    _ ≤ 4 * R ^ (4 / 5 : ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num))
      (by positivity)
    _ ≤ _ := by linarith

theorem route_strong_scale_outer_radius {d : ℕ} {r R : ℝ} (hd : 64 ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ r) (hrR : r * (d : ℝ) ≤ R) :
    1 ≤ r ∧ r ≤ R ∧ (64 : ℝ) ^ 5 ≤ R := by
  have hd64 : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 1 ≤ r := (Real.one_le_exp (by positivity)).trans hscale
  have hrR' : r ≤ R := by nlinarith
  have hd5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) hd64 5
  refine ⟨hr, hrR', ?_⟩
  linarith [Real.add_one_le_exp ((d : ℝ) ^ 5)]

/-- One Brownian discrepancy uses at most two units of the exclusion radius;
ten units remain for the two subsequent concatenation transfers. -/
theorem Parameters.route_brownian_exclusion_margin {d : ℕ} (p : Parameters d)
    (hd : 1 ≤ d) (hr : 1 ≤ p.r) {a : ℝ} (ha : 0 ≤ a) (har : a ≤ p.r ^ 2)
    (n : ℕ) :
    (a + n) ^ (1 / 3 + 5 * p.xi) ≤
      2 * (if n ≤ ⌊p.r ^ (5 / 2 : ℝ)⌋₊ then p.r else (n : ℝ) ^ (2 / 5 : ℝ)) := by
  obtain ⟨hα0, hα, _, _⟩ := p.local_exclusion_error_exponents hd
  split_ifs with hn
  · have hnmax : (n : ℝ) ≤ p.r ^ (5 / 2 : ℝ) :=
      (by exact_mod_cast hn : (n : ℝ) ≤ (⌊p.r ^ (5 / 2 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    convert expanding_error_early hr ha (show (0 : ℝ) ≤ n by positivity)
      hα0 hα (by norm_num : (0 : ℝ) ≤ 1) (by simpa using har) hnmax using 1
    norm_num
  · have hnmin : p.r ^ (5 / 2 : ℝ) ≤ (n : ℝ) := by
      have hf := Nat.lt_floor_add_one (p.r ^ (5 / 2 : ℝ))
      have hi : (⌊p.r ^ (5 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ n := by
        exact_mod_cast (show ⌊p.r ^ (5 / 2 : ℝ)⌋₊ + 1 ≤ n by omega)
      linarith
    convert (expanding_error_late hr ha hα0 hα
      (by norm_num : (0 : ℝ) ≤ 1) (by simpa using har) hnmin).2 using 1
    norm_num

theorem Parameters.route_concat_exclusion_margin {d : ℕ} (p : Parameters d)
    (hd : 1 ≤ d) (hr : 1 ≤ p.r) {b : ℝ} (hb : 0 ≤ b) (hbr : b ≤ 2 * p.r ^ 2)
    (n : ℕ) :
    (b + n) ^ (3 * p.xi) ≤
      3 * (if n ≤ ⌊p.r ^ (5 / 2 : ℝ)⌋₊ then p.r else (n : ℝ) ^ (2 / 5 : ℝ)) := by
  obtain ⟨_, _, hα0, hα⟩ := p.local_exclusion_error_exponents hd
  split_ifs with hn
  · have hnmax : (n : ℝ) ≤ p.r ^ (5 / 2 : ℝ) :=
      (by exact_mod_cast hn : (n : ℝ) ≤ (⌊p.r ^ (5 / 2 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    convert expanding_error_early hr hb (show (0 : ℝ) ≤ n by positivity)
      hα0 hα (by norm_num : (0 : ℝ) ≤ 2) hbr hnmax using 1
    norm_num
  · have hnmin : p.r ^ (5 / 2 : ℝ) ≤ (n : ℝ) := by
      have hf := Nat.lt_floor_add_one (p.r ^ (5 / 2 : ℝ))
      have hi : (⌊p.r ^ (5 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ n := by
        exact_mod_cast (show ⌊p.r ^ (5 / 2 : ℝ)⌋₊ + 1 ≤ n by omega)
      linarith
    convert (expanding_error_late hr hb hα0 hα
      (by norm_num : (0 : ℝ) ≤ 2) hbr hnmin).2 using 1
    norm_num

end Capacity
