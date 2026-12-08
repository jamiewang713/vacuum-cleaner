import Capacity.PoissonRadialMoments
import Capacity.CellGeometry

/-! Dimension-explicit bounds for the radii of balls of volume one and d.
The cube comparisons are geometric consequences, not scale assumptions. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem volume_ball_from_normalized {d : ℕ} {r0 r : ℝ}
    (hr0 : 0 < r0) (hv : volume (ball (0 : Space d) r0) = 1) (hr : 0 < r) :
    volume (ball (0 : Space d) r) = ENNReal.ofReal ((r / r0) ^ d) := by
  nth_rw 1 [← div_mul_cancel₀ r hr0.ne']
  rw [Measure.addHaar_ball_mul_of_pos volume _ (div_pos hr hr0),
    finrank_euclideanSpace, Fintype.card_fin, hv, mul_one]

theorem normalized_ball_radius_lower {d : ℕ} (hd : 0 < d) {r0 : ℝ}
    (hr0 : 0 < r0) (hv : volume (ball (0 : Space d) r0) = 1) :
    (1 / 2 : ℝ) ≤ r0 := by
  have hsub : ball (0 : Space d) r0 ⊆ closedCube 0 (2 * r0) := by
    intro y hy i
    have hn : ‖y‖ < r0 := by simpa only [mem_ball, dist_zero_right] using hy
    have hc := PiLp.norm_apply_le y i
    simp only [Real.norm_eq_abs] at hc
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  have hm := measure_mono (μ := volume) hsub
  rw [hv, closedCube_volume _ (by positivity)] at hm
  have hh := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hm
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at hh
  by_contra h
  have hp := pow_lt_one₀ (by positivity : (0 : ℝ) ≤ 2 * r0)
    (by linarith : 2 * r0 < 1) hd.ne'
  linarith

theorem normalized_ball_radius_upper {d : ℕ} (hd : 0 < d) {r0 : ℝ}
    (hr0 : 0 < r0) (hv : volume (ball (0 : Space d) r0) = 1) :
    r0 ≤ Real.sqrt d / 2 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsub : closedCube (0 : Space d) 1 ⊆ closedBall 0 (Real.sqrt d / 2) := by
    intro y hy
    have hsum : (∑ i : Fin d, dist (y i) (0 : ℝ) ^ 2) ≤ (d : ℝ) / 4 := by
      calc
        _ ≤ ∑ _i : Fin d, (1 / 4 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi := hy i
          simp only [PiLp.zero_apply, sub_zero] at hi
          rw [Real.dist_eq, sub_zero]
          nlinarith [abs_nonneg (y i)]
        _ = _ := by simp; ring
    change (∑ i : Fin d, dist (y i) ((0 : Space d) i) ^ 2) ≤ (d : ℝ) / 4 at hsum
    rw [← PiLp.dist_sq_eq_of_L2] at hsum
    change dist y 0 ≤ Real.sqrt d / 2
    have hs := Real.sq_sqrt (Nat.cast_nonneg d)
    nlinarith [dist_nonneg (x := y) (y := (0 : Space d)), Real.sqrt_nonneg (d : ℝ)]
  have hm := measure_mono (μ := volume) hsub
  rw [closedCube_volume _ zero_le_one, one_pow, ENNReal.ofReal_one,
    Measure.addHaar_closedBall_eq_addHaar_ball] at hm
  have hs : 0 < Real.sqrt (d : ℝ) / 2 := by positivity
  rw [volume_ball_from_normalized hr0 hv hs] at hm
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at hh
  by_contra h
  have hratio : Real.sqrt d / 2 / r0 < 1 := (div_lt_one hr0).mpr (lt_of_not_ge h)
  have hp := pow_lt_one₀ (div_pos hs hr0).le hratio hd.ne'
  linarith

theorem comparison_ball_radius_upper {d : ℕ} (hd : 0 < d) {ρ : ℝ}
    (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d) :
    ρ ≤ (d : ℝ) * Real.sqrt d / 2 := by
  obtain ⟨r0, hr0, hv0⟩ := exists_ball_radius_of_volume hd (M := 1) zero_lt_one
  rw [ENNReal.ofReal_one] at hv0
  have hvol := volume_ball_from_normalized hr0 hv0 hρ
  rw [hv] at hvol
  have heq := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at heq
  have hdim : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : ρ / r0 ≤ d := by
    by_contra h
    have hh : (d : ℝ) < ρ / r0 := lt_of_not_ge h
    have hp := le_self_pow₀ (hdim.trans hh.le) hd.ne'
    linarith
  have hr' := (div_le_iff₀ hr0).mp hr
  have hu := mul_le_mul_of_nonneg_left (normalized_ball_radius_upper hd hr0 hv0)
    (Nat.cast_nonneg d)
  linarith

end Capacity
