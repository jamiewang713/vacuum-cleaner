import Capacity.H2DensityTransfer
import Capacity.DemonRetryScale

/-! Deterministic scale choices for the H2-to-concatenation implication.
H2 is used at m/16 and at its exact window length. All thresholds depend
only on fixed parameters, never on the initial point or the split time. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

def h2LocalScale (m : ℕ) : ℝ := (m : ℝ) / 16

theorem h2LocalScale_tendsto : Tendsto h2LocalScale atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num)

theorem h2LocalScale_sqrt (m : ℕ) :
    Real.sqrt (h2LocalScale m) = Real.sqrt m / 4 := by
  norm_num [h2LocalScale, Real.sqrt_div]

theorem h2_inner_radius {d : ℕ} (hd : 4 ≤ d) (T : ℝ) :
    Real.sqrt T / d ≤ H2DensityParameters.innerRadius d T := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  unfold H2DensityParameters.innerRadius
  apply (div_le_iff₀ hd0).2
  have hcancel : (1 - 3 / (d : ℝ)) * Real.sqrt T * d =
      ((d : ℝ) - 3) * Real.sqrt T := by field_simp
  rw [hcancel]
  nlinarith [Real.sqrt_nonneg T]

namespace H2DensityParameters

theorem window_local_eq (p : H2DensityParameters) (m : ℕ) :
    p.window (h2LocalScale m) = ⌈((m : ℝ) / 16) ^ (p.exponent / 2)⌉₊ := by
  rw [window, ← Real.rpow_div_two_eq_sqrt _ (by unfold h2LocalScale; positivity)]
  rfl

theorem window_local_tendsto (p : H2DensityParameters) (hε : 0 < p.exponent) :
    Tendsto (fun m => p.window (h2LocalScale m)) atTop atTop := by
  simp_rw [window_local_eq]
  exact tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by linarith : 0 < p.exponent / 2)).comp h2LocalScale_tendsto)

theorem window_local_le_retry (p : H2DensityParameters) (hε : 0 ≤ p.exponent) (m : ℕ) :
    p.window (h2LocalScale m) ≤ radialRetryWindow p.exponent m := by
  rw [window_local_eq]
  apply Nat.ceil_mono
  exact Real.rpow_le_rpow (by positivity) (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
    (by linarith)

theorem window_local_le_horizon (p : H2DensityParameters)
    (hε : 0 ≤ p.exponent) (hε1 : p.exponent ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    p.window (h2LocalScale m) ≤ m := by
  apply (p.window_local_le_retry hε m).trans
  apply Nat.ceil_le.mpr
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact (Real.rpow_le_rpow_of_exponent_le hmR (by linarith : p.exponent / 2 ≤ 1)).trans_eq
    (Real.rpow_one _)

theorem retry_le_window_local_eventually (p : H2DensityParameters) (hε : 0 < p.exponent) :
    ∀ᶠ m : ℕ in atTop,
      radialRetryWindow (p.exponent / 2) m ≤ p.window (h2LocalScale m) := by
  have ht := (tendsto_rpow_atTop (by linarith : 0 < p.exponent / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop ((16 : ℝ) ^ (p.exponent / 2))),
    eventually_ge_atTop 1] with m hlarge hm
  rw [window_local_eq]
  apply Nat.ceil_mono
  change (m : ℝ) ^ (p.exponent / 2 / 2) ≤ ((m : ℝ) / 16) ^ (p.exponent / 2)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [Real.div_rpow hm0.le (by norm_num)]
  apply (le_div_iff₀ (by positivity : 0 < (16 : ℝ) ^ (p.exponent / 2))).2
  calc
    _ ≤ (m : ℝ) ^ (p.exponent / 2 / 2) * (m : ℝ) ^ (p.exponent / 4) :=
      mul_le_mul_of_nonneg_left hlarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hm0]; congr 1; ring

theorem window_local_spending_eventually (p : H2DensityParameters)
    (hε : 0 ≤ p.exponent) (hε1 : p.exponent ≤ 1) :
    ∀ᶠ m : ℕ in atTop,
      ((m + p.window (h2LocalScale m) : ℕ) : ℝ) <
        Real.sqrt (h2LocalScale m) ^ 2 * Real.log (Real.sqrt (h2LocalScale m)) ^ 3 := by
  have ht := Real.tendsto_log_atTop.comp (Real.tendsto_sqrt_atTop.comp h2LocalScale_tendsto)
  filter_upwards [ht.eventually (eventually_ge_atTop 4), eventually_ge_atTop 1] with m hl hm
  have hw : ((m + p.window (h2LocalScale m) : ℕ) : ℝ) ≤ 2 * m := by
    exact_mod_cast (show m + p.window (h2LocalScale m) ≤ 2 * m from
      by have := p.window_local_le_horizon hε hε1 hm; omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : 4 ≤ Real.log (Real.sqrt (h2LocalScale m)) := hl
  have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hlog 3
  rw [Real.sq_sqrt (by unfold h2LocalScale; positivity)]
  norm_num at hcube
  have hmul := mul_le_mul_of_nonneg_left hcube hm0.le
  dsimp [h2LocalScale] at *
  nlinarith

end H2DensityParameters

theorem h2_coarse_radius_comparison {d m : ℕ} (hd : 0 < d) :
    Real.sqrt (2 * m : ℕ) ≤ (8 * (d : ℝ)) * (Real.sqrt (h2LocalScale m) / d) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  rw [h2LocalScale_sqrt]
  have heq : (8 * (d : ℝ)) * (Real.sqrt m / 4 / d) = 2 * Real.sqrt m := by
    field_simp; ring
  rw [heq]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem h2_history_volume_eventually {d : ℕ} (hd : 9 ≤ d)
    {ρ M : ℝ} (hρ : 0 ≤ ρ) (hM : 0 < M) :
    ∀ᶠ m : ℕ in atTop,
      (2 * ((2 * m : ℕ) : ℝ≥0∞) + 1) *
        volume (ball (0 : Space d) (Real.sqrt d + occupancyJumpRadius d (2 * m) ρ)) ≤
      ENNReal.ofReal (M * (Real.sqrt (h2LocalScale m) / d) ^ ((d : ℝ) / 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let M' := M / (8 * (d : ℝ)) ^ ((d : ℝ) / 2)
  have hM' : 0 < M' := by dsimp [M']; positivity
  have ht : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
  filter_upwards [ht.eventually (occupancy_history_envelope_eventually_le_sqrt_growth hd hρ hM')]
    with m hm
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ M' * ((8 * (d : ℝ)) * (Real.sqrt (h2LocalScale m) / d)) ^ ((d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) (h2_coarse_radius_comparison (by omega))
          (by positivity)) hM'.le
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      dsimp [M']
      field_simp

theorem h2_covering_scale_eventually {d : ℕ} (hd : 3 ≤ d) (ρ : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      ((2 * m : ℕ) : ℝ) * occupancyJumpRadius d (2 * m) ρ ≤
        ((16 * d * m : ℕ) : ℝ) * (Real.sqrt (h2LocalScale m) / d) := by
  have ht : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
  filter_upwards [ht.eventually (occupancyJumpRadius_eventually_le_sqrt hd ρ)] with m hm
  have hj := hm.trans (h2_coarse_radius_comparison (by omega : 0 < d))
  have hh := mul_le_mul_of_nonneg_left hj (show (0 : ℝ) ≤ (2 * m : ℕ) by positivity)
  push_cast at hh ⊢
  nlinarith only [hh]

end Capacity
