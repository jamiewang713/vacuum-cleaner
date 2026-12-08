import Capacity.DemonFiniteRadiusGeometry
import Capacity.PoissonOccupancyScale

/-! At the unconditional occupancy jump radius, thickened swept volume grows
at most quadratically in the horizon. For d > 8 this is eventually below
M * (sqrt m)^(d/2), for any fixed positive M. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

def occupancyHistoryCoefficient (d : ℕ) (ρ : ℝ) : ℝ :=
  384 * (Real.sqrt d + 2 * ρ) ^ d

theorem occupancy_history_envelope_le_quadratic {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (2 * (m : ℝ≥0∞) + 1) *
        volume (ball (0 : Space d) (Real.sqrt d + occupancyJumpRadius d m ρ)) ≤
      ENNReal.ofReal (occupancyHistoryCoefficient d ρ * (m : ℝ) ^ 2) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp1 : 1 ≤ (m : ℝ) ^ (1 / (d : ℝ)) :=
    Real.one_le_rpow hm1 (by positivity)
  have hroot : ((m : ℝ) ^ (1 / (d : ℝ))) ^ d = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le, one_div_mul_cancel hd0, Real.rpow_one]
  have hr : Real.sqrt d + occupancyJumpRadius d m ρ ≤
      (Real.sqrt d + 2 * ρ) * (m : ℝ) ^ (1 / (d : ℝ)) := by
    unfold occupancyJumpRadius
    nlinarith [mul_le_mul_of_nonneg_left hp1 (Real.sqrt_nonneg (d : ℝ))]
  have hb : volume (ball (0 : Space d) (Real.sqrt d + occupancyJumpRadius d m ρ)) ≤
      ENNReal.ofReal (128 * (Real.sqrt d + 2 * ρ) ^ d * m) := by
    apply (volume_ball_le_uniform hd 0 (by unfold occupancyJumpRadius; positivity)).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 128 * ((Real.sqrt d + 2 * ρ) * (m : ℝ) ^ (1 / (d : ℝ))) ^ d := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by unfold occupancyJumpRadius; positivity) hr d) (by norm_num)
      _ = _ := by rw [mul_pow, hroot]; ring
  calc
    _ ≤ (2 * (m : ℝ≥0∞) + 1) * ENNReal.ofReal (128 * (Real.sqrt d + 2 * ρ) ^ d * m) :=
      mul_le_mul' le_rfl hb
    _ = ENNReal.ofReal ((2 * (m : ℝ) + 1) * (128 * (Real.sqrt d + 2 * ρ) ^ d * m)) := by
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add,
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold occupancyHistoryCoefficient
      have h := mul_le_mul_of_nonneg_right (show 2 * (m : ℝ) + 1 ≤ 3 * m by linarith)
        (show 0 ≤ 128 * (Real.sqrt d + 2 * ρ) ^ d * (m : ℝ) by positivity)
      nlinarith

theorem occupancy_history_envelope_eventually_le_sqrt_growth {d : ℕ} (hd : 9 ≤ d)
    {ρ M : ℝ} (hρ : 0 ≤ ρ) (hM : 0 < M) :
    ∀ᶠ m : ℕ in atTop, (2 * (m : ℝ≥0∞) + 1) *
      volume (ball (0 : Space d) (Real.sqrt d + occupancyJumpRadius d m ρ)) ≤
        ENNReal.ofReal (M * (Real.sqrt m) ^ ((d : ℝ) / 2)) := by
  have hdR : (9 : ℝ) ≤ d := by exact_mod_cast hd
  have ht := (tendsto_rpow_atTop (show 0 < (d : ℝ) / 4 - 2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (occupancyHistoryCoefficient d ρ / M)),
    eventually_ge_atTop 1] with m hlarge hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hC : occupancyHistoryCoefficient d ρ ≤ M * (m : ℝ) ^ ((d : ℝ) / 4 - 2) := by
    have h := (div_le_iff₀ hM).mp hlarge
    simpa only [Function.comp_apply, mul_comm] using h
  apply (occupancy_history_envelope_le_quadratic (by omega) (by omega) hρ).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (M * (m : ℝ) ^ ((d : ℝ) / 4 - 2)) * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm0.le,
        ← Real.rpow_natCast (m : ℝ) 2, mul_assoc, ← Real.rpow_add hm0]
      congr 2
      norm_num
      ring

theorem occupancyJumpRadius_eventually_le_sqrt {d : ℕ} (hd : 3 ≤ d) (ρ : ℝ) :
    ∀ᶠ m : ℕ in atTop, occupancyJumpRadius d m ρ ≤ Real.sqrt m := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hexp : 0 < (1 / 2 : ℝ) - 1 / (d : ℝ) := by
    have h := (div_lt_iff₀ hd0).mpr (show (1 : ℝ) < (1 / 2) * d by linarith)
    linarith
  have ht := (tendsto_rpow_atTop hexp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * ρ)), eventually_ge_atTop 1]
    with m hm hm1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  calc
    occupancyJumpRadius d m ρ ≤ (m : ℝ) ^ ((1 / 2 : ℝ) - 1 / d) * (m : ℝ) ^ (1 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hm0.le _)
    _ = Real.sqrt m := by
      rw [← Real.rpow_add hm0, sub_add_cancel, Real.sqrt_eq_rpow]

end Capacity
