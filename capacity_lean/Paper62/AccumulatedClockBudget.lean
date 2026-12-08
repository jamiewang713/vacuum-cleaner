import Paper62.InductionBlockClock

/-! Summing the bias and the exceptional events for the Section 5 holding times. -/
noncomputable section
open scoped ENNReal
namespace Capacity.Paper62

/-- The total mean removed over all blocks is at most 1/n at the one-block
tail and rms bounds of p. 18. -/
theorem accumulated_clock_bias_budget {d n b k : ℕ} (hd : 0 < d) (np : 0 < n) (dn : d ≤ n)
    (bn : b ≤ n) (kn : k ≤ n) (large : 10^12 ≤ Real.log n) :
    (k:ℝ)*(256*(8*b*unitVolumeRadius d*(b+4))^2)*
      Real.sqrt (101*Real.exp (-(Real.log n)^2/16000)) ≤ (n:ℝ)⁻¹ := by
  let x := Real.log n
  have xp : 10^12 ≤ x := large
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have rad := normalized_ball_radius_upper hd (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius hd 0)
  have ad : unitVolumeRadius d ≤ n := by
    have dsmall : (d:ℝ) ≤ n := Nat.cast_le.mpr dn
    linarith [Real.sqrt_le_self_iff.mpr (Or.inr dp)]
  have bsmall : (b:ℝ) ≤ n := Nat.cast_le.mpr bn
  have poly : 8*(b:ℝ)*unitVolumeRadius d*(b+4) ≤ 40*(n:ℝ)^3 := by
    have h := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left bsmall (by norm_num : (0:ℝ)≤8)) ad
      (unitVolumeRadius_pos d).le (by positivity)) (show (b:ℝ)+4 ≤ 5*n by linarith) (by positivity) (by positivity)
    nlinarith only [h]
  have moments := mul_le_mul (Nat.cast_le.mpr kn : (k:ℝ) ≤ n)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [unitVolumeRadius_pos d]) poly 2)
      (by norm_num : (0:ℝ)≤256)) (by positivity) npos.le
  let E := Real.exp (-x^2/32000)
  have ee : Real.exp (-x^2/16000) = E*E := by dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  have root : Real.sqrt (101*Real.exp (-x^2/16000)) ≤ 11*E := by
    apply (Real.sqrt_le_left (by dsimp [E]; positivity)).mpr
    rw [ee]; nlinarith only [sq_nonneg E]
  have pay : (n:ℝ)^8*E ≤ Real.exp (-x) := by
    rw [← Real.exp_log npos,← Real.exp_nat_mul,show E = Real.exp (-x^2/32000) from rfl,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change 8*x + -x^2/32000 ≤ -x
    nlinarith only [mul_nonneg (show 0 ≤ x-288000 by linarith) (show 0≤x by linarith)]
  have money : 4505600*Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp x]
  rw [← one_div,le_div_iff₀ npos]
  have joint := mul_le_mul moments root (Real.sqrt_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_right joint npos.le).trans
  calc
    _ = 4505600*((n:ℝ)^8*E) := by ring
    _ ≤ 4505600*Real.exp (-x) := mul_le_mul_of_nonneg_left pay (by norm_num)
    _ ≤ 1 := money

theorem accumulated_clock_failure_budget {n k : ℕ} (np : 0 < n) (kn : k ≤ n) (large : 10^12 ≤ Real.log n) :
    let x := Real.log n
    let z := Real.log (2*(n:ℝ))
    (k:ℝ≥0∞)*ENNReal.ofReal (101*Real.exp (-x^2/16000))+ENNReal.ofReal (Real.exp (-z^2)) ≤
      ENNReal.ofReal (102*Real.exp (-x^2/32000)) := by
  intro x z
  have xp : 10^12 ≤ x := large
  have np' : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have xz : x ≤ z := by dsimp [x,z]; rw [Real.log_mul (by norm_num) np'.ne']; linarith [Real.log_two_gt_d9]
  have pk : (k:ℝ)*Real.exp (-x^2/16000) ≤ Real.exp (-x^2/32000) := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kn) (Real.exp_pos _).le).trans
    rw [← Real.exp_log np',← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change x + -x^2/16000 ≤ -x^2/32000
    nlinarith only [mul_nonneg (show 0 ≤ x-32000 by linarith) (show 0 ≤ x by linarith)]
  have ztail : Real.exp (-z^2) ≤ Real.exp (-x^2/32000) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [sq_nonneg x,pow_le_pow_left₀ (by linarith : 0 ≤ x) xz 2]
  apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
  simp (disch := first | positivity | finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal]
  nlinarith only [pk,ztail]

end Capacity.Paper62
