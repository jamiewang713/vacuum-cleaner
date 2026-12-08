import Capacity.DemonConcentrationError
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-! Quantitative short-time history avoidance for polynomial local volume.
At a search radius of volume d, every polynomial time horizon and polynomial
larger-neighborhood volume have a super-polynomially small comparison cost.
The first-step swept volume remains separate. No assertion about how often
these geometric conditions hold is included in this result. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem referenceVolumeError_eq_of_volume {d : ℕ} {ρ : ℝ} (V : ℝ≥0∞)
    (hvol : volume (ball (0 : Space d) ρ) = d) :
    referenceVolumeError d ρ V =
      (1 / 2 : ℝ≥0∞) ^ d * d +
        (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * d) * V +
        2 * ENNReal.ofReal (Real.exp (-(d : ℝ))) := by
  have hhalf : volume (ball (0 : Space d) (ρ / 2)) =
      (1 / 2 : ℝ≥0∞) ^ d * volume (ball (0 : Space d) ρ) := by
    rw [show ρ / 2 = (1 / 2 : ℝ) * ρ by ring,
      Measure.addHaar_ball_mul_of_pos volume 0 (by norm_num : (0 : ℝ) < 1 / 2),
      finrank_euclideanSpace, Fintype.card_fin,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  simp only [referenceVolumeError, hhalf, hvol, ENNReal.toReal_natCast]

def concentrationErrorEnvelope (p q d : ℕ) : ℝ :=
  (d : ℝ) ^ (p + 1) * (1 / 2 : ℝ) ^ d +
    (d : ℝ) ^ (p + q + 1) * (Real.sqrt 15 / 4) ^ d +
    3 * (d : ℝ) ^ p * Real.exp (-(d : ℝ)) +
    (d : ℝ) ^ (2 * p + 1) * (Real.sqrt 3 / 2) ^ d

theorem concentrationErrorEnvelope_nonneg (p q d : ℕ) :
    0 ≤ concentrationErrorEnvelope p q d := by
  unfold concentrationErrorEnvelope
  positivity

theorem concentration_error_le_envelope {d N p q : ℕ} {ρ : ℝ} {V : ℝ≥0∞}
    (hvol : volume (ball (0 : Space d) ρ) = d) (hN : N ≤ d ^ p)
    (hV : V ≤ (d : ℝ≥0∞) ^ q) :
    (N - 1 : ℕ) * referenceVolumeError d ρ V + finiteComparisonError d N ρ ≤
      ENNReal.ofReal (concentrationErrorEnvelope p q d) := by
  have hc : (N.choose 2 : ℝ≥0∞) ≤ (d : ℝ≥0∞) ^ (2 * p) := by
    have h := (Nat.choose_le_pow N 2).trans (Nat.pow_le_pow_left hN 2)
    rw [← pow_mul, Nat.mul_comm p 2] at h
    exact_mod_cast h
  have hn : (N : ℝ≥0∞) ≤ (d : ℝ≥0∞) ^ p := by exact_mod_cast hN
  have hn' : ((N - 1 : ℕ) : ℝ≥0∞) ≤ (d : ℝ≥0∞) ^ p := by
    exact_mod_cast (Nat.sub_le N 1).trans hN
  rw [referenceVolumeError_eq_of_volume V hvol]
  unfold finiteComparisonError
  rw [hvol, ENNReal.toReal_natCast]
  calc
    _ ≤ (d : ℝ≥0∞) ^ p * ((1 / 2 : ℝ≥0∞) ^ d * d +
        (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * d) * (d : ℝ≥0∞) ^ q +
        2 * ENNReal.ofReal (Real.exp (-(d : ℝ)))) +
        ((d : ℝ≥0∞) ^ (2 * p) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * d) +
          (d : ℝ≥0∞) ^ p * ENNReal.ofReal (Real.exp (-(d : ℝ)))) := by
      gcongr
    _ = _ := by
      simp (disch := positivity) only [concentrationErrorEnvelope, ENNReal.ofReal_add,
        ENNReal.ofReal_mul, ENNReal.ofReal_pow,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one,
        pow_add, pow_one]
      ring

theorem concentrationErrorEnvelope_scaled_tendsto (p q k : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ k * concentrationErrorEnvelope p q d) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (k + p + 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one (k + p + q + 1)
    (by positivity : 0 ≤ Real.sqrt 15 / 4)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)] : Real.sqrt 15 / 4 < 1)
  have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + p)).comp
    tendsto_natCast_atTop_atTop).const_mul 3
  have h4 := tendsto_pow_const_mul_const_pow_of_lt_one (k + 2 * p + 1)
    (by positivity : 0 ≤ Real.sqrt 3 / 2)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] : Real.sqrt 3 / 2 < 1)
  convert ((h1.add h2).add h3).add h4 using 1 <;>
    try simp only [add_zero, mul_zero]
  funext d
  simp only [concentrationErrorEnvelope, Function.comp_def, pow_add, pow_one]
  ring

theorem concentrationErrorEnvelope_eventually_small (p q k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, concentrationErrorEnvelope p q d ≤ ε / (d : ℝ) ^ k := by
  have hb := (concentrationErrorEnvelope_scaled_tendsto p q k).eventually (gt_mem_nhds hε)
  filter_upwards [hb, eventually_ge_atTop 1] with d hd hd1
  have hp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hd.le)

theorem concentration_error_eventually_small (p q k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (ρ : ℝ) (N : ℕ) (V : ℝ≥0∞),
      volume (ball (0 : Space d) ρ) = d → N ≤ d ^ p → V ≤ (d : ℝ≥0∞) ^ q →
      (N - 1 : ℕ) * referenceVolumeError d ρ V + finiteComparisonError d N ρ ≤
        ENNReal.ofReal (ε / (d : ℝ) ^ k) := by
  filter_upwards [concentrationErrorEnvelope_eventually_small p q k hε] with d hd ρ N V hv hN hV
  exact (concentration_error_le_envelope hv hN hV).trans (ENNReal.ofReal_le_ofReal hd)

/-- Uniformity includes the Poisson law, saved history, and every positive
polynomial horizon. Only the two displayed geometric volume bounds remain. -/
theorem demon_early_history_eventually_small (p q k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (config : Ω → Configuration d), UnitPoissonCountLaw μ config →
      ∀ (r : Demon.Record d) (n N : ℕ) (ρ : ℝ) (v : ℝ≥0∞),
      0 < N → N ≤ d ^ p → 0 < ρ → volume (ball (0 : Space d) ρ) = d →
      volume (ball (r.2 n) ρ ∩ closure (Demon.history r n)) ≤ v →
      volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (Demon.history r n)) ≤ (d : ℝ≥0∞) ^ q →
      poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n N} ≤
        v + ENNReal.ofReal (ε / (d : ℝ) ^ k) := by
  filter_upwards [concentration_error_eventually_small p q k hε, eventually_ge_atTop 1]
    with d hd hd1 Ω _ μ config hProcess r n N ρ v hN hNp hρ hvol hfirst hlarger
  have h := hProcess.demon_early_concentration_le_of_volumes (by omega) r n hN hρ hρ hfirst hlarger
  exact h.trans (by
    rw [add_assoc]
    exact add_le_add le_rfl (hd ρ N ((d : ℝ≥0∞) ^ q) hvol hNp le_rfl))

end Capacity
