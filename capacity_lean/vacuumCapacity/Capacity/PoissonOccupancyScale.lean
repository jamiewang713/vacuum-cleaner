import Capacity.PoissonOccupancyGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A quantitative horizon-dependent jump radius. At radius
2*rho*N^(1/d), with Vol(B(0,rho))=d, the occupancy window has volume d*N.
For fixed dimension the resulting exceptional probability decays exponentially. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

def occupancyJumpRadius (d N : ℕ) (ρ : ℝ) : ℝ :=
  2 * ρ * (N : ℝ) ^ (1 / (d : ℝ))

theorem occupancyJumpRadius_pos (d : ℕ) {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < occupancyJumpRadius d N ρ := by
  unfold occupancyJumpRadius
  positivity

theorem occupancyJumpRadius_half_volume {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {ρ : ℝ} (hvol : volume (ball (0 : Space d) ρ) = d) :
    volume (ball (0 : Space d) (occupancyJumpRadius d N ρ / 2)) = (N : ℝ≥0∞) * d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : ((N : ℝ) ^ (1 / (d : ℝ))) ^ d = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, one_div_mul_cancel hd0, Real.rpow_one]
  rw [show occupancyJumpRadius d N ρ / 2 = (N : ℝ) ^ (1 / (d : ℝ)) * ρ by
      unfold occupancyJumpRadius; ring,
    Measure.addHaar_ball_mul_of_pos volume 0 (Real.rpow_pos_of_pos hN0 _) ρ,
    finrank_euclideanSpace, Fintype.card_fin, hvol, hpow, ENNReal.ofReal_natCast]

def occupancyJumpEnvelope (d N : ℕ) : ℝ :=
  (((4 * d * N + 3 : ℕ) : ℝ) ^ d) * Real.exp (-(N : ℝ))

theorem occupancyJumpError_le_envelope {d N : ℕ} {J : ℝ}
    (hvolume : 4 * (N : ℝ) ≤ (volume (ball (0 : Space d) (J / 2))).toReal) :
    occupancyJumpError d N J ≤ ENNReal.ofReal (occupancyJumpEnvelope d N) := by
  have hp : (2 : ℝ) ^ N ≤ Real.exp (N : ℝ) := by
    calc
      _ ≤ Real.exp 1 ^ N := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) N
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  have he : (2 : ℝ) ^ N * Real.exp (-(volume (ball (0 : Space d) (J / 2))).toReal / 2) ≤
      Real.exp (-(N : ℝ)) := by
    calc
      _ ≤ Real.exp (N : ℝ) * Real.exp (-(volume (ball (0 : Space d) (J / 2))).toReal / 2) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = Real.exp ((N : ℝ) - (volume (ball (0 : Space d) (J / 2))).toReal / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  unfold occupancyJumpError occupancyJumpEnvelope
  rw [← ENNReal.ofReal_natCast (4 * d * N + 3),
    ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (by positivity))

theorem occupancyJumpEnvelope_eventually_exponential (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, occupancyJumpEnvelope d N ≤ Real.exp (-(N : ℝ) / 2) := by
  let C : ℝ := (4 * (d : ℝ) + 3) ^ d
  have ht : Tendsto (fun N : ℕ => C * (N : ℝ) ^ d * Real.exp (-(N : ℝ) / 2))
      atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) (1 / 2)
      (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul C
    convert h using 1
    · funext N
      simp only [Function.comp_apply, Real.rpow_natCast]
      rw [show -(1 / 2 : ℝ) * (N : ℝ) = -(N : ℝ) / 2 by ring]
      ring
    · simp
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with N hsmall hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbase : ((4 * d * N + 3 : ℕ) : ℝ) ≤ (4 * (d : ℝ) + 3) * N := by
    push_cast
    nlinarith
  have hpower := pow_le_pow_left₀ (Nat.cast_nonneg (4 * d * N + 3)) hbase d
  have hsplit : Real.exp (-(N : ℝ)) = Real.exp (-(N : ℝ) / 2) * Real.exp (-(N : ℝ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    occupancyJumpEnvelope d N ≤ ((4 * (d : ℝ) + 3) * N) ^ d * Real.exp (-(N : ℝ)) :=
      mul_le_mul_of_nonneg_right hpower (Real.exp_pos _).le
    _ = (C * (N : ℝ) ^ d * Real.exp (-(N : ℝ) / 2)) * Real.exp (-(N : ℝ) / 2) := by
      rw [mul_pow, hsplit]
      dsimp [C]
      ring
    _ ≤ 1 * Real.exp (-(N : ℝ) / 2) := mul_le_mul_of_nonneg_right hsmall.le (Real.exp_pos _).le
    _ = _ := one_mul _

theorem UnitPoissonCountLaw.finite_jump_occupancy_radius_le
    {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d) (hN : 0 < N)
    (start : Space d) {ρ : ℝ} (hρ : 0 < ρ) (hvol : volume (ball (0 : Space d) ρ) = d) :
    poissonGreedyLaw μ config start (finiteJumpEvent N (occupancyJumpRadius d N ρ)) ≤
      ENNReal.ofReal (occupancyJumpEnvelope d N) := by
  apply (hProcess.finite_jump_probability_le_occupancy (by omega) start N
    (occupancyJumpRadius_pos d hN hρ)).trans
  apply occupancyJumpError_le_envelope
  rw [occupancyJumpRadius_half_volume (by omega) hN hvol, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem UnitPoissonCountLaw.finite_range_occupancy_radius_le
    {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d) (hN : 0 < N)
    (start : Space d) {ρ : ℝ} (hρ : 0 < ρ) (hvol : volume (ball (0 : Space d) ρ) = d) :
    poissonGreedyLaw μ config start
      (finiteVisit (ball start ((N : ℝ) * occupancyJumpRadius d N ρ))ᶜ N) ≤
        ENNReal.ofReal (occupancyJumpEnvelope d N) := by
  apply (hProcess.finite_ball_exit_le_occupancy (by omega) start N
    (occupancyJumpRadius_pos d hN hρ)).trans
  apply occupancyJumpError_le_envelope
  rw [occupancyJumpRadius_half_volume (by omega) hN hvol, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

end Capacity
