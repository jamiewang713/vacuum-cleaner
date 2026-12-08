import Capacity.PoissonRadialMoments
import Capacity.SparseSetAvoidance928
import Mathlib.MeasureTheory.Integral.Gamma

/-! The reference second moment in (1.2) of the Brownian coupling paper. -/

noncomputable section

open MeasureTheory Set

namespace Capacity.Paper62

/-- Layer cake applied to the normalized squared length of the actual first jump. -/
theorem firstJump_secondMoment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 2 ≤ d) :
    ∫ y : Space d, ‖y‖ ^ 2 ∂poissonFirstJumpLaw μ config =
      unitVolumeRadius d ^ 2 * Real.Gamma (1 + 2 / (d : ℝ)) := by
  let a := unitVolumeRadius d
  have ha : 0 < a := unitVolumeRadius_pos d
  have hd' : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd'
  have hv := volume_ball_unitVolumeRadius hd' (0 : Space d)
  let ν := poissonFirstJumpLaw μ config
  have hi : Integrable (fun y : Space d => (‖y‖ / a) ^ 2) ν := by
    simpa only [div_pow] using (hProcess.integrable_firstJump_norm_pow hd' ha hv hd).div_const (a ^ 2)
  have htail (t : ℝ) (ht : 0 < t) :
      ν.real {y : Space d | t ≤ (‖y‖ / a) ^ 2} = Real.exp (-(t ^ ((d : ℝ) / 2))) := by
    have he : {y : Space d | t ≤ (‖y‖ / a) ^ 2} =
        {y | t ^ ((d : ℝ) / 2) ≤ normalizedRadialPower a y} := by
      ext y
      have hy : 0 ≤ ‖y‖ / a := div_nonneg (norm_nonneg y) ha.le
      have hp : ((‖y‖ / a) ^ 2) ^ ((d : ℝ) / 2) = normalizedRadialPower a y := by
        unfold normalizedRadialPower
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy, ← Real.rpow_natCast]
        congr 1
        push_cast
        ring
      change (t ≤ _) ↔ t ^ ((d : ℝ) / 2) ≤ normalizedRadialPower a y
      rw [← hp, Real.rpow_le_rpow_iff ht.le (sq_nonneg _) (by positivity)]
    rw [Measure.real, he, hProcess.normalizedRadialPower_tail hd' ha hv (Real.rpow_pos_of_pos ht _),
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hnorm : ∫ y : Space d, (‖y‖ / a) ^ 2 ∂ν = Real.Gamma (1 + 2 / (d : ℝ)) := by
    rw [hi.integral_eq_integral_meas_le (.of_forall (fun _ => sq_nonneg _))]
    calc
      _ = ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ ((d : ℝ) / 2))) :=
        setIntegral_congr_fun measurableSet_Ioi htail
      _ = _ := by
        rw [integral_exp_neg_rpow (by positivity)]
        congr 1
        ring
  calc
    _ = ∫ y : Space d, a ^ 2 * (‖y‖ / a) ^ 2 ∂ν := by
      apply integral_congr_ae
      exact .of_forall (fun y => by dsimp; field_simp)
    _ = _ := by rw [integral_const_mul, hnorm]

end Capacity.Paper62
