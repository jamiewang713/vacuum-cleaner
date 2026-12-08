import Capacity.JumpComparisonScales

/-! The earlier cutoff floor(r^(3/2)) lies between the initial block and
the original r^2/2 cutoff, and its Brownian error is smaller than r/2. -/

noncomputable section
namespace Capacity.Parameters

def localExitTime {d : ℕ} (p : Parameters d) : ℕ := ⌊p.r ^ (3 / 2 : ℝ)⌋₊

theorem localExitTime_bounds {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    4 ≤ p.localExitTime ∧ p.r ≤ (p.localExitTime : ℝ) ∧
    p.r ^ (3 / 2 : ℝ) / 4 ≤ (p.localExitTime - 1 : ℕ) ∧
    p.localExitTime ≤ ⌊p.r ^ 2 / 2⌋₊ ∧
    ⌊p.L ^ (1 / 3 : ℝ)⌋₊ ≤ p.localExitTime ∧
    p.localExitTime ≤ ⌊2 * p.R ^ 2⌋₊ := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr : 0 < p.r := zero_lt_one.trans_le hr1
  have hr16 : 16 ≤ p.r := by have := Real.add_one_le_exp ((d : ℝ) ^ 2); nlinarith [hp.2.2.1]
  have hs : 4 ≤ Real.sqrt p.r := by
    have h := Real.sqrt_le_sqrt hr16
    norm_num at h
    exact h
  have hsquare := Real.sq_sqrt hr.le
  have heq : p.r ^ (3 / 2 : ℝ) = p.r * Real.sqrt p.r := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have htime4 : (4 : ℝ) ≤ p.r ^ (3 / 2 : ℝ) := by rw [heq]; nlinarith
  have hN4 : 4 ≤ p.localExitTime := Nat.le_floor htime4
  have hf := Nat.lt_floor_add_one (p.r ^ (3 / 2 : ℝ))
  change p.r ^ (3 / 2 : ℝ) < (p.localExitTime : ℝ) + 1 at hf
  have hrN : p.r ≤ (p.localExitTime : ℝ) := by rw [heq] at hf; nlinarith
  have hNr : p.r ^ (3 / 2 : ℝ) / 4 ≤ (p.localExitTime - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p.localExitTime), Nat.cast_one]
    linarith
  have hhalf : p.r ^ (3 / 2 : ℝ) ≤ p.r ^ 2 / 2 := by
    rw [heq]
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt p.r - 2 by linarith) (Real.sqrt_nonneg p.r),
      mul_nonneg hr.le (show 0 ≤ p.r - 2 * Real.sqrt p.r by nlinarith)]
  have hNhalf : p.localExitTime ≤ ⌊p.r ^ 2 / 2⌋₊ := Nat.floor_mono hhalf
  have hKN : ⌊p.L ^ (1 / 3 : ℝ)⌋₊ ≤ p.localExitTime := by
    have hL1 := (p.admissible_scale_bounds hp).2.1
    have hpow : p.L ^ (1 / 3 : ℝ) ≤ p.L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hLr : p.L ≤ p.r := by linarith [p.four_mul_L_le_r hp]
    exact Nat.floor_le_of_le ((hpow.trans hLr).trans hrN)
  have hrR : p.r ≤ p.R := hp.2.2.2.1.trans (div_le_self (by unfold R; positivity) (by linarith))
  have hR : ⌊p.r ^ 2 / 2⌋₊ ≤ ⌊2 * p.R ^ 2⌋₊ := Nat.floor_mono (by
    nlinarith [pow_le_pow_left₀ hr.le hrR 2])
  exact ⟨hN4, hrN, hNr, hNhalf, hKN, hNhalf.trans hR⟩

theorem localExitTime_brownian_error_quarter {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {k : ℕ} (hk : k ≤ p.localExitTime) :
    ((p.localExitTime : ℝ) + k) ^ (1 / 3 + 5 * p.xi) ≤ p.r / 4 := by
  obtain ⟨hN4, _, _, hNhalf, _, _⟩ := p.localExitTime_bounds hp
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr : 0 < p.r := zero_lt_one.trans_le hr1
  have hNr : (p.localExitTime : ℝ) ≤ p.r ^ 2 / 2 :=
    (by exact_mod_cast hNhalf : (p.localExitTime : ℝ) ≤ (⌊p.r ^ 2 / 2⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hkr : (k : ℝ) ≤ p.localExitTime := by exact_mod_cast hk
  have hN4r : (4 : ℝ) ≤ p.localExitTime := by exact_mod_cast hN4
  have hξ : 1 / 3 + 5 * p.xi ≤ (3 / 8 : ℝ) := by
    have hi : p.xi ≤ (1 / 120 : ℝ) := by
      unfold xi
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hquarter := p.quarter_power_local_radius_ge_forty hp
  have hprod : p.r ^ (3 / 4 : ℝ) * p.r ^ (1 / 4 : ℝ) = p.r := by
    rw [← Real.rpow_add hr]
    norm_num
  calc
    _ ≤ ((p.localExitTime : ℝ) + k) ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hξ
    _ ≤ (p.r ^ (2 : ℕ)) ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ = p.r ^ (3 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
    _ ≤ p.r / 4 := by nlinarith [mul_le_mul_of_nonneg_left hquarter (Real.rpow_nonneg hr.le (3 / 4 : ℝ))]

theorem localExitTime_brownian_error {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {k : ℕ} (hk : k ≤ p.localExitTime) :
    ((p.localExitTime : ℝ) + k) ^ (1 / 3 + 5 * p.xi) ≤ p.r / 2 := by
  have hr := (p.admissible_scale_bounds hp).1
  exact (p.localExitTime_brownian_error_quarter hp hk).trans (by linarith)

end Capacity.Parameters
