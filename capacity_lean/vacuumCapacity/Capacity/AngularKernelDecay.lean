import Capacity.RadialHistoryKernel

/-! Explicit polynomial decay of the isotropic ball bound. The denominator
is controlled by a Euclidean annulus; no spatial H1 estimate is assumed. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

theorem radialBand_volume_lower {d : ℕ} (hd : 0 < d) {R r : ℝ}
    (hr : 0 < r) (hR : 2 * r ≤ R) :
    ENNReal.ofReal (r * (R - r) ^ (d - 1)) * volume (ball (0 : Space d) 1) ≤
      volume (radialBand (d := d) R r) := by
  have hR0 : 0 < R := by linarith
  have hinner : 0 ≤ R - r := by linarith
  have hsub : ball (0 : Space d) R \ closedBall 0 (R - r) ⊆ radialBand R r := by
    intro z hz
    have hzlo : R - r < ‖z‖ := by
      simpa only [mem_closedBall, dist_zero_right, not_le] using hz.2
    have hzhi : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz.1
    change |‖z‖ - R| < r
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hvol : volume (ball (0 : Space d) R \ closedBall 0 (R - r)) =
      ENNReal.ofReal (R ^ d - (R - r) ^ d) * volume (ball (0 : Space d) 1) := by
    rw [measure_sdiff (closedBall_subset_ball (by linarith : R - r < R))
      measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
      Measure.addHaar_ball_of_pos volume _ hR0,
      Measure.addHaar_closedBall volume _ hinner, finrank_euclideanSpace_fin,
      ← ENNReal.sub_mul (fun _ _ => measure_ball_lt_top.ne),
      ← ENNReal.ofReal_sub _ (pow_nonneg hinner d)]
  have hpow : (R - r) ^ (d - 1) ≤ R ^ (d - 1) :=
    pow_le_pow_left₀ hinner (by linarith) _
  have hinnerpow : (R - r) ^ d = (R - r) * (R - r) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have houterpow : R ^ d = R * R ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hdiff : r * (R - r) ^ (d - 1) ≤ R ^ d - (R - r) ^ d := by
    rw [hinnerpow, houterpow]
    nlinarith [mul_le_mul_of_nonneg_left hpow hR0.le]
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hdiff) le_rfl).trans
    ((le_of_eq hvol.symm).trans (measure_mono hsub))

theorem angularBallBound_le_ratio {d : ℕ} (hd : 0 < d) {r : ℝ}
    (hr : 0 < r) (z : Space d) (hz : 2 * r ≤ ‖z‖) :
    angularBallBound d r z ≤ ENNReal.ofReal
      ((2 * r) ^ d / (r * (‖z‖ - r) ^ (d - 1))) := by
  have hden : 0 < r * (‖z‖ - r) ^ (d - 1) := by
    have : 0 < ‖z‖ - r := by linarith
    positivity
  calc
    _ ≤ volume (ball (0 : Space d) (2 * r)) /
        (ENNReal.ofReal (r * (‖z‖ - r) ^ (d - 1)) * volume (ball (0 : Space d) 1)) :=
      ENNReal.div_le_div_left (radialBand_volume_lower hd hr hz) _
    _ = _ := by
      rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 2 * r),
        finrank_euclideanSpace_fin,
        ENNReal.mul_div_mul_right _ _ (ne_of_gt (measure_ball_pos volume _ (by norm_num)))
          measure_ball_lt_top.ne,
        ← ENNReal.ofReal_div_of_pos hden]

theorem angularBallBound_le_power {d : ℕ} (hd : 0 < d) {r : ℝ}
    (hr : 0 < r) (z : Space d) (hz : 2 * r ≤ ‖z‖) :
    angularBallBound d r z ≤ ENNReal.ofReal
      (2 * (4 * r / ‖z‖) ^ (d - 1)) := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hhalf : 0 < ‖z‖ / 2 := by positivity
  have hbase : ‖z‖ / 2 ≤ ‖z‖ - r := by linarith
  have hden : 0 < r * (‖z‖ / 2) ^ (d - 1) := by positivity
  have hpow : (2 * r) ^ d = (2 * r) * (2 * r) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  apply (angularBallBound_le_ratio hd hr z hz).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2 * r) ^ d / (r * (‖z‖ / 2) ^ (d - 1)) := by
      exact div_le_div_of_nonneg_left (by positivity) hden
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhalf.le hbase _) hr.le)
    _ = 2 * (4 * r / ‖z‖) ^ (d - 1) := by
      rw [hpow]
      have heq : (2 * r) / (‖z‖ / 2) = 4 * r / ‖z‖ := by ring
      calc
        _ = 2 * ((2 * r) / (‖z‖ / 2)) ^ (d - 1) := by
          simp only [div_pow]
          rw [show 2 * r * (2 * r) ^ (d - 1) = r * (2 * (2 * r) ^ (d - 1)) by ring,
            mul_div_mul_left _ _ hr.ne', mul_div_assoc]
        _ = _ := by rw [heq]

def angularDecayCoefficient (d : ℕ) (r : ℝ) : ℝ := 2 * (4 * r) ^ (d - 1)

theorem angularDecayCoefficient_nonneg (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ angularDecayCoefficient d r := by unfold angularDecayCoefficient; positivity

theorem angularBallBound_le_rpow {d : ℕ} (hd : 0 < d) {r : ℝ}
    (hr : 0 < r) (z : Space d) (hz : 2 * r ≤ ‖z‖) :
    angularBallBound d r z ≤ ENNReal.ofReal
      (angularDecayCoefficient d r * ‖z‖ ^ (1 - (d : ℝ))) := by
  have he : (1 : ℝ) - d = -((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  apply (angularBallBound_le_power hd hr z hz).trans_eq
  congr 1
  rw [he, Real.rpow_neg (norm_nonneg z), Real.rpow_natCast, div_pow]
  unfold angularDecayCoefficient
  ring

theorem angularBallBound_le_of_norm_ge {d : ℕ} (hd : 0 < d) {r b : ℝ}
    (hr : 0 < r) (hb : 2 * r ≤ b) (z : Space d) (hz : b ≤ ‖z‖) :
    angularBallBound d r z ≤ ENNReal.ofReal
      (angularDecayCoefficient d r * b ^ (1 - (d : ℝ))) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact (angularBallBound_le_rpow hd hr z (hb.trans hz)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < b) hz (by linarith))
      (angularDecayCoefficient_nonneg d hr.le)))

end Capacity
