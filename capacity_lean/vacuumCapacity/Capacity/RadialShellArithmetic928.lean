import Capacity.SparseSetAvoidance928

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

theorem shell_power_difference928 {d : ℕ} (hd : 0 < d)
    {r η : ℝ} (hr : 0 < r) (hη : 0 ≤ η) :
    (d : ℝ) * η * r ^ (d - 1) ≤ (r + η) ^ d - r ^ d := by
  have hb := one_add_mul_le_pow
    (show (-2 : ℝ) ≤ η / r from (by norm_num : (-2 : ℝ) ≤ 0).trans (div_nonneg hη hr.le)) d
  have h := mul_le_mul_of_nonneg_right hb (pow_nonneg hr.le d)
  have he : (1 + η / r) * r = r + η := by field_simp
  rw [← mul_pow, he] at h
  have hp : r ^ d = r * r ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have hl : (1 + (d : ℝ) * (η / r)) * r ^ d = r ^ d + d * η * r ^ (d - 1) := by
    rw [add_mul, one_mul]
    conv_lhs => rhs; rw [hp]
    field_simp
  rw [hl] at h
  linarith

theorem shifted_rpow_div_pow_antitone928 {d : ℕ} (hd : 2 ≤ d)
    {R r η : ℝ} (hR : 0 < R) (hRr : R ≤ r) (hη : 0 ≤ η) :
    (r + η) ^ ((d : ℝ) / 2) / r ^ (d - 1) ≤
      (R + η) ^ ((d : ℝ) / 2) / R ^ (d - 1) := by
  have hr : 0 < r := hR.trans_le hRr
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase : 1 ≤ r / R := (le_div_iff₀ hR).mpr (by simpa using hRr)
  have he : (d : ℝ) / 2 ≤ ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    linarith
  have hsum : r + η ≤ (r / R) * (R + η) := by
    have hh := mul_le_mul_of_nonneg_right hbase hη
    have hcancel : (r / R) * R = r := div_mul_cancel₀ _ hR.ne'
    nlinarith
  have hp : (r + η) ^ ((d : ℝ) / 2) ≤
      (r / R) ^ (d - 1) * (R + η) ^ ((d : ℝ) / 2) := by
    calc
      _ ≤ ((r / R) * (R + η)) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hsum (by positivity)
      _ = (r / R) ^ ((d : ℝ) / 2) * (R + η) ^ ((d : ℝ) / 2) :=
        Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_natCast (r / R) (d - 1)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hbase he) (by positivity)
  apply (div_le_div_iff₀ (pow_pos hr _) (pow_pos hR _)).mpr
  have h := mul_le_mul_of_nonneg_right hp (pow_nonneg hR.le (d - 1))
  have hc : (r / R) ^ (d - 1) * R ^ (d - 1) = r ^ (d - 1) := by
    rw [← mul_pow, div_mul_cancel₀ _ hR.ne']
  rw [mul_right_comm _ _ (R ^ (d - 1)), hc, mul_comm] at h
  simpa only [mul_comm] using h

/-- Angular probability bound; all its parameters already occur in the manuscript. -/
def shellRate928 (d : ℕ) (R η : ℝ) : ℝ :=
  (R + η) ^ ((d : ℝ) / 2) /
    ((d : ℝ) * η * Real.sqrt (unitBallCoefficient d) * R ^ (d - 1))

theorem shellRate928_nonneg (d : ℕ) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 ≤ η) :
    0 ≤ shellRate928 d R η := by unfold shellRate928; positivity

theorem shellRate928_mul_sphere_mass {d : ℕ} (hd : 0 < d)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    shellRate928 d R η * ((d : ℝ) * unitBallCoefficient d) =
      Real.sqrt (unitBallCoefficient d) * (R + η) ^ ((d : ℝ) / 2) /
        (η * R ^ (d - 1)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ := unitBallCoefficient_pos d
  have hs : 0 < Real.sqrt (unitBallCoefficient d) := Real.sqrt_pos.mpr hκ
  unfold shellRate928
  field_simp
  nlinarith [Real.sq_sqrt hκ.le]

theorem shellRate928_dimension_mul {d : ℕ} (hd : 0 < d)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    (d : ℝ) * shellRate928 d R η =
      (R / η) * (1 + η / R) ^ ((d : ℝ) / 2) /
        Real.sqrt (unitBallCoefficient d * R ^ d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ := unitBallCoefficient_pos d
  have hs : 0 < Real.sqrt (unitBallCoefficient d) := Real.sqrt_pos.mpr hκ
  have hq : 0 < R ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hR _
  have hroot : Real.sqrt (unitBallCoefficient d * R ^ d) =
      Real.sqrt (unitBallCoefficient d) * R ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_mul hκ.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast R d, ← Real.rpow_mul hR.le]
    congr 1
    ring
  have hplus : (R + η) ^ ((d : ℝ) / 2) =
      R ^ ((d : ℝ) / 2) * (1 + η / R) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow hR.le (by positivity)]
    congr 1
    field_simp
  have hqSq : (R ^ ((d : ℝ) / 2)) ^ 2 = R ^ d := by
    rw [← Real.rpow_natCast (R ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hR.le]
    norm_num
  have hp : R * R ^ (d - 1) = R ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  unfold shellRate928
  rw [hroot, hplus]
  field_simp
  nlinarith [hqSq, hp]

end Capacity
