import Capacity.DemonDensityJumpPrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Numerical choices for once-style retries. A polynomial good-time gap
and a log-square number of attempts give the fine discrepancy scale.
No geometric density estimate is assumed in these numerical lemmas. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

def radialRetryWindow (ξ : ℝ) (m : ℕ) : ℕ := ⌈(m : ℝ) ^ (ξ / 2)⌉₊

def radialRetryAttempts (m : ℕ) : ℕ := ⌈Real.log (m : ℝ) ^ 2⌉₊

theorem radialRetryWindow_tendsto {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (radialRetryWindow ξ) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < ξ / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem log_square_add_eventually_le_rpow {α A C : ℝ}
    (hα : 0 < α) (hA : 0 < A) :
    ∀ᶠ m : ℕ in atTop, A * (Real.log (m : ℝ) ^ 2 + C) ≤ (m : ℝ) ^ α := by
  have hl := ((isLittleO_log_rpow_rpow_atTop 2 hα).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by positivity : 0 < 1 / (2 * A))
  have hp := ((tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (2 * A * C))
  filter_upwards [hl, hp] with m hl hp
  change ‖Real.log (m : ℝ) ^ (2 : ℝ)‖ ≤ 1 / (2 * A) * ‖(m : ℝ) ^ α‖ at hl
  change 2 * A * C ≤ (m : ℝ) ^ α at hp
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (m : ℝ))),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) α)] at hl
  have hmul := mul_le_mul_of_nonneg_left hl hA.le
  have hcancel : A * (1 / (2 * A) * (m : ℝ) ^ α) = (m : ℝ) ^ α / 2 := by
    field_simp
  rw [hcancel] at hmul
  nlinarith

theorem radialRetry_displacement_eventually {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 < B) :
    ∀ᶠ m : ℕ in atTop,
      2 * (B * ((radialRetryWindow ξ m : ℝ) + 2)) *
        ((radialRetryAttempts m : ℝ) + 1) * ((radialRetryWindow ξ m : ℝ) + 1) ≤
          (m : ℝ) ^ (2 * ξ) := by
  filter_upwards [log_square_add_eventually_le_rpow (C := 2) hξ
    (by positivity : 0 < 32 * B), eventually_ge_atTop 1] with m hlog hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  let p := (m : ℝ) ^ (ξ / 2)
  have hp : 1 ≤ p := Real.one_le_rpow hm1 (by linarith)
  have hL : (radialRetryWindow ξ m : ℝ) ≤ p + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hm0.le (ξ / 2))).le
  have hK : (radialRetryAttempts m : ℝ) + 1 ≤ Real.log (m : ℝ) ^ 2 + 2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg (Real.log (m : ℝ)))
    dsimp [radialRetryAttempts]
    linarith
  have hp2 : p ^ 2 = (m : ℝ) ^ ξ := by
    dsimp [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    congr 1
    norm_num
  have hpair : ((radialRetryWindow ξ m : ℝ) + 2) *
      ((radialRetryWindow ξ m : ℝ) + 1) ≤ 16 * p ^ 2 := by
    have h := mul_le_mul (by linarith : (radialRetryWindow ξ m : ℝ) + 2 ≤ 4 * p)
      (by linarith : (radialRetryWindow ξ m : ℝ) + 1 ≤ 4 * p)
      (by positivity) (by positivity)
    nlinarith
  calc
    _ = (2 * B * ((radialRetryAttempts m : ℝ) + 1)) *
        (((radialRetryWindow ξ m : ℝ) + 2) * ((radialRetryWindow ξ m : ℝ) + 1)) := by ring
    _ ≤ (2 * B * (Real.log (m : ℝ) ^ 2 + 2)) * (16 * p ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) hpair (by positivity) (by positivity)
    _ = (32 * B * (Real.log (m : ℝ) ^ 2 + 2)) * (m : ℝ) ^ ξ := by rw [← hp2]; ring
    _ ≤ (m : ℝ) ^ ξ * (m : ℝ) ^ ξ := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = _ := by rw [← Real.rpow_add hm0]; congr 1; ring

theorem radialRetry_jump_error_eventually {ξ c : ℝ} (hξ : 0 < ξ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) + 1) * Real.exp (-(radialRetryWindow ξ m : ℝ) / 2) ≤
        Real.exp (-c * Real.log (m : ℝ) ^ 2) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [log_square_add_eventually_le_rpow (C := 0)
    (by linarith : 0 < ξ / 2) (by positivity : 0 < 2 * (c + 2)),
    ht.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2] with m hlog hl hm
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  change 1 ≤ Real.log (m : ℝ) at hl
  have hL : (m : ℝ) ^ (ξ / 2) ≤ (radialRetryWindow ξ m : ℝ) := Nat.le_ceil _
  have hpoly : (m : ℝ) + 1 ≤ Real.exp (2 * Real.log (m : ℝ)) := by
    rw [show 2 * Real.log (m : ℝ) = (2 : ℕ) * Real.log (m : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hm0]
    nlinarith
  calc
    _ ≤ Real.exp (2 * Real.log (m : ℝ)) * Real.exp (-(radialRetryWindow ξ m : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = Real.exp (2 * Real.log (m : ℝ) - (radialRetryWindow ξ m : ℝ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log (m : ℝ) - 1)])

theorem radialRetry_failure_pow_le {q : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (hq : q ≤ ENNReal.ofReal (Real.exp (-c))) (m : ℕ) :
    q ^ radialRetryAttempts m ≤ ENNReal.ofReal (Real.exp (-c * Real.log (m : ℝ) ^ 2)) := by
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-c)) ^ radialRetryAttempts m := pow_le_pow_left' hq _
    _ = ENNReal.ofReal (Real.exp (-c * (radialRetryAttempts m : ℝ))) := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.log (m : ℝ) ^ 2)) hc
      dsimp [radialRetryAttempts]
      linarith))

end Capacity
