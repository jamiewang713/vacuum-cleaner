import Capacity.JumpComparisonScales

/-! Quantitative margins for jumps of size sqrt(L). These use the original
admissible scales; the capacity buffer and obstacle are unchanged. -/

noncomputable section
namespace Capacity.Parameters

theorem fourth_root_le_quarter_sqrt {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) :
    p.L ^ (1 / 4 : ℝ) ≤ Real.sqrt p.L / 4 := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have hroot : 4 ≤ p.L ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le (p.exp_half_dim_le_L hp)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.exp_mul] at h
    have he := (Real.add_one_le_exp ((d : ℝ) / 2 * (1 / 4 : ℝ))).trans h
    linarith
  have heq : p.L ^ (1 / 4 : ℝ) * p.L ^ (1 / 4 : ℝ) = Real.sqrt p.L := by
    rw [← Real.rpow_add hL, Real.sqrt_eq_rpow]
    norm_num
  nlinarith

theorem sqrt_jump_initial_error {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    {k : ℕ} (hk : k ≤ ⌊p.L ^ (1 / 3 : ℝ)⌋₊) :
    ((⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) + k) ^ (1 / 3 + 5 * p.xi) ≤
      Real.sqrt p.L / 4 := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have hroot : 2 ≤ p.L ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le (p.exp_half_dim_le_L hp)
      (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.exp_mul] at h
    have he := (Real.add_one_le_exp ((d : ℝ) / 2 * (1 / 6 : ℝ))).trans h
    linarith
  have hmul : p.L ^ (1 / 6 : ℝ) * p.L ^ (1 / 3 : ℝ) = Real.sqrt p.L := by
    rw [← Real.rpow_add hL, Real.sqrt_eq_rpow]
    norm_num
  have hfloor := Nat.floor_le (show 0 ≤ p.L ^ (1 / 3 : ℝ) by positivity)
  have hkr : (k : ℝ) ≤ (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hk
  have hbase : (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) + k ≤ Real.sqrt p.L := by
    nlinarith [mul_le_mul_of_nonneg_right hroot (show 0 ≤ p.L ^ (1 / 3 : ℝ) by positivity)]
  have hK : (2 : ℝ) ≤ (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) :=
    by exact_mod_cast (p.jump_initial_time_log_bounds hp hd).1
  have hξ : 1 / 3 + 5 * p.xi ≤ (1 / 2 : ℝ) := by
    have hi : p.xi ≤ (1 / 100 : ℝ) := by
      unfold xi
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  calc
    _ ≤ ((⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) + k) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) ≤ k by positivity]) hξ
    _ ≤ (Real.sqrt p.L) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    _ = p.L ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
      norm_num
    _ ≤ _ := p.fourth_root_le_quarter_sqrt hp hd

theorem local_concatenation_error_le_quarter_sqrt {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    {n k : ℕ} (hclock : (n : ℝ) + k ≤ p.r ^ 2) :
    ((n : ℝ) + k) ^ (3 * p.xi) ≤ Real.sqrt p.L / 4 := by
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have heq : (p.r ^ (2 : ℕ)) ^ (3 * p.xi) = p.L ^ (3 / 25 : ℝ) := by
    rw [← Real.rpow_natCast]
    unfold L xi
    rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
    congr 1
    field_simp
    ring
  calc
    _ ≤ (p.r ^ (2 : ℕ)) ^ (3 * p.xi) :=
      Real.rpow_le_rpow (by positivity) hclock (by unfold xi; positivity)
    _ = p.L ^ (3 / 25 : ℝ) := heq
    _ ≤ p.L ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (p.admissible_scale_bounds hp).2.1 (by norm_num)
    _ ≤ _ := p.fourth_root_le_quarter_sqrt hp hd

end Capacity.Parameters
