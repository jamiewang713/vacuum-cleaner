import Capacity.AngularKernelDecay
import Mathlib.Analysis.SpecificLimits.Basic

/-! Integrating the isotropic kernel against polynomial volume growth.
The geometry concerns the full set, including all exterior search balls. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

theorem dyadic_angular_mass_term_le_geometric {d : ℕ} (hd : 4 ≤ d)
    {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ((2 : ℝ) ^ j * h) ^ (1 - (d : ℝ)) *
        ((2 : ℝ) ^ (j + 1) * h) ^ ((d : ℝ) / 2) ≤
      ((2 * h) ^ ((d : ℝ) / 2) * h ^ (1 - (d : ℝ))) * ((1 : ℝ) / 2) ^ j := by
  let e := 1 - (d : ℝ)
  let q := (d : ℝ) / 2
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have heq : e + q ≤ -1 := by dsimp [e, q]; linarith
  have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have houter : (2 : ℝ) ^ (j + 1) * h = (2 : ℝ) ^ j * (2 * h) := by
    rw [pow_succ, mul_assoc]
  change ((2 : ℝ) ^ j * h) ^ e * ((2 : ℝ) ^ (j + 1) * h) ^ q ≤
    ((2 * h) ^ q * h ^ e) * ((1 : ℝ) / 2) ^ j
  calc
    _ = ((2 * h) ^ q * h ^ e) * ((2 : ℝ) ^ j) ^ (e + q) := by
      rw [houter, Real.mul_rpow (by positivity) hh.le,
        Real.mul_rpow (by positivity) (by positivity), Real.rpow_add (by positivity) e q]
      ring
    _ ≤ ((2 * h) ^ q * h ^ e) * ((2 : ℝ) ^ j) ^ (-1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hpow heq) (by positivity)
    _ = _ := by rw [Real.rpow_neg_one, ← inv_pow]; norm_num

def angularGrowthCoefficient (d : ℕ) (r : ℝ) : ℝ :=
  2 * angularDecayCoefficient d r * (2 : ℝ) ^ ((d : ℝ) / 2)

theorem angularGrowthCoefficient_nonneg (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ angularGrowthCoefficient d r := by
  unfold angularGrowthCoefficient
  exact mul_nonneg (mul_nonneg (by norm_num) (angularDecayCoefficient_nonneg d hr))
    (by positivity)

theorem angularBallBound_integral_le_growth {d : ℕ} (hd : 4 ≤ d)
    (F : Set (Space d)) {r h M : ℝ} (hr : 0 < r) (hh : 2 * r ≤ h) (hM : 0 ≤ M)
    (hsep : ∀ z ∈ F, h ≤ ‖z‖)
    (hmass : ∀ ρ : ℝ, h ≤ ρ → volume (F ∩ ball 0 ρ) ≤
      ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    (∫⁻ z in F, angularBallBound d r z) ≤
      ENNReal.ofReal (angularGrowthCoefficient d r * M * h ^ (1 - (d : ℝ) / 2)) := by
  have hh0 : 0 < h := by linarith
  let K := angularDecayCoefficient d r
  let D := (2 * h) ^ ((d : ℝ) / 2) * h ^ (1 - (d : ℝ))
  have hK : 0 ≤ K := angularDecayCoefficient_nonneg d hr.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let shell (j : ℕ) := (F ∩ ball 0 ((2 : ℝ) ^ (j + 1) * h)) \
    ball 0 ((2 : ℝ) ^ j * h)
  have hcover : F ⊆ ⋃ j : ℕ, shell j := by
    intro z hz
    have hratio : 1 ≤ ‖z‖ / h := (le_div_iff₀ hh0).mpr (by simpa using hsep z hz)
    obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
    refine mem_iUnion.mpr ⟨j, ⟨⟨hz, ?_⟩, ?_⟩⟩
    · simpa only [mem_ball, dist_zero_right] using (div_lt_iff₀ hh0).mp hjhi
    · simpa only [mem_ball, dist_zero_right, not_lt] using (le_div_iff₀ hh0).mp hjlo
  have hshell (j : ℕ) : (∫⁻ z in shell j, angularBallBound d r z) ≤
      (ENNReal.ofReal K * ENNReal.ofReal M * ENNReal.ofReal D) * ((1 : ℝ≥0∞) / 2) ^ j := by
    have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hbase : h ≤ (2 : ℝ) ^ j * h := by nlinarith
    have houter : h ≤ (2 : ℝ) ^ (j + 1) * h := by
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j + 1)
      nlinarith
    calc
      _ ≤ ∫⁻ _z in shell j, ENNReal.ofReal (K * ((2 : ℝ) ^ j * h) ^ (1 - (d : ℝ))) := by
        apply setLIntegral_mono measurable_const
        intro z hz
        exact angularBallBound_le_of_norm_ge (by omega) hr (hh.trans hbase) z
          (by simpa only [mem_ball, dist_zero_right, not_lt] using hz.2)
      _ = ENNReal.ofReal (K * ((2 : ℝ) ^ j * h) ^ (1 - (d : ℝ))) * volume (shell j) := by simp
      _ ≤ ENNReal.ofReal (K * ((2 : ℝ) ^ j * h) ^ (1 - (d : ℝ))) *
          ENNReal.ofReal (M * ((2 : ℝ) ^ (j + 1) * h) ^ ((d : ℝ) / 2)) :=
        mul_le_mul' le_rfl ((measure_mono sdiff_subset).trans (hmass _ houter))
      _ = (ENNReal.ofReal K * ENNReal.ofReal M) * ENNReal.ofReal
          (((2 : ℝ) ^ j * h) ^ (1 - (d : ℝ)) *
            ((2 : ℝ) ^ (j + 1) * h) ^ ((d : ℝ) / 2)) := by
        rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hM,
          ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 : ℝ) ^ j * h) ^ (1 - (d : ℝ)))]
        ring
      _ ≤ (ENNReal.ofReal K * ENNReal.ofReal M) * ENNReal.ofReal (D * ((1 : ℝ) / 2) ^ j) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (dyadic_angular_mass_term_le_geometric hd hh0 j))
      _ = _ := by
        rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
  have hDeq : D = (2 : ℝ) ^ ((d : ℝ) / 2) * h ^ (1 - (d : ℝ) / 2) := by
    dsimp [D]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hh0.le, mul_assoc, ← Real.rpow_add hh0]
    congr 2
    ring
  calc
    _ ≤ ∫⁻ z in ⋃ j : ℕ, shell j, angularBallBound d r z :=
      lintegral_mono' (Measure.restrict_mono hcover le_rfl) le_rfl
    _ ≤ ∑' j : ℕ, ∫⁻ z in shell j, angularBallBound d r z := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, (ENNReal.ofReal K * ENNReal.ofReal M * ENNReal.ofReal D) *
        ((1 : ℝ≥0∞) / 2) ^ j := ENNReal.tsum_le_tsum hshell
    _ = (ENNReal.ofReal K * ENNReal.ofReal M * ENNReal.ofReal D) * 2 := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      norm_num
    _ = _ := by
      rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (mul_nonneg hK hM),
        ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hK hM) hD)]
      congr 1
      rw [hDeq]
      dsimp [K, angularGrowthCoefficient]
      ring

end Capacity
