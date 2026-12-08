import Paper62.EntranceDoublingBudget

/-! The final comparison cost on the radius range of Lemma 6.2. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem entrance_log_scale {α : ℝ} (hα : 0<α) (K : ℝ) (m : ℕ) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)^m ≤ (d:ℝ)^(-K)*Real.exp (α*d) := by
  filter_upwards [eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr hα) (show (0:ℝ)<1 by norm_num) (m+⌈K⌉₊),
    eventually_ge_atTop 1] with d grow hd
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have kpow : (d:ℝ)^K ≤ (d:ℝ)^⌈K⌉₊ := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le d1 (Nat.le_ceil K)
  rw [one_mul,pow_add,← Real.exp_nat_mul,mul_comm (d:ℝ) α] at grow
  rw [Real.rpow_neg dp.le,inv_mul_eq_div,le_div_iff₀ (Real.rpow_pos_of_pos dp K)]
  exact (mul_le_mul_of_nonneg_left kpow (pow_nonneg dp.le m)).trans grow

/-- A logarithmic-square exception can be deducted after paying for the terminal Brownian tube,
all dyadic doublings and the polynomial seed. The cutoff here is exactly the stated radius range. -/
theorem entrance_terminal_budget {α c C k : ℝ} (hα : 0<α) (hc : 0<c) (hC : 0<C) (hk : 0<k)
    (K A B : ℝ) : ∀ᶠ d : ℕ in atTop, ∀ s : ℝ, 0<s → (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log s →
      C*Real.exp (-c*(Real.log s)^2) ≤ k/(d:ℝ)^40*Real.exp (-B*(d:ℝ)^4)*s^(-A) := by
  let L := |Real.log C-Real.log k|+40+|B|+|A|
  filter_upwards [entrance_log_scale hα K 4,tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 1 (L/c))]
    with d grow size
  intro s sp cutoff
  have d1 : (1:ℝ) ≤ d := (le_max_left ..).trans size
  have dp := zero_lt_one.trans_le d1
  have dx : (d:ℝ) ≤ Real.log s := (le_self_pow₀ d1 (by decide : 4≠0)).trans (grow.trans cutoff)
  have x1 := d1.trans dx
  have x0 := zero_le_one.trans x1
  have cd : L ≤ Real.log s*c := (div_le_iff₀ hc).mp ((le_max_right ..).trans (size.trans dx))
  have a := mul_le_mul_of_nonneg_right cd x0
  have b := mul_le_mul_of_nonneg_left (grow.trans cutoff) (abs_nonneg B)
  have b' := mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg dp.le 4)
  have a' := mul_le_mul_of_nonneg_right (le_abs_self A) x0
  have logd := (Real.log_le_sub_one_of_pos dp).trans (by linarith only [dx] : (d:ℝ)-1 ≤ Real.log s)
  have l := (le_abs_self (Real.log C-Real.log k)).trans (le_mul_of_one_le_right (abs_nonneg _) x1)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_mul (by positivity) (Real.rpow_pos_of_pos sp _).ne',
    Real.log_rpow sp,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,Real.log_div hk.ne' (pow_pos dp 40).ne',
    Real.log_pow]
  dsimp only [L] at a
  push_cast
  linarith only [a,b,b',a',logd,l]

end Capacity.Paper62

