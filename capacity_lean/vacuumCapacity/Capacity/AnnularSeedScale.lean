import Capacity.AnnularSeed
import Capacity.CellGeometry
import Capacity.NormalizedBallRadii
import Capacity.AnnularSeedDepth
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-! Uniform large-dimension specialization of the finite initial block.
All scale and error premises are discharged by deterministic estimates;
no new stochastic hypothesis is introduced. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal Topology

namespace Capacity

def seedErrorEnvelope (d : ℕ) : ℝ :=
  (d : ℝ) ^ 13 * (1 / 2 : ℝ) ^ d +
    (d : ℝ) ^ 13 / 4 * (Real.sqrt 15 / 4) ^ d +
    3 * (d : ℝ) ^ 12 * Real.exp (-(d : ℝ)) +
    (d : ℝ) ^ 25 * (Real.sqrt 3 / 2) ^ d

theorem seedErrorEnvelope_nonneg (d : ℕ) : 0 ≤ seedErrorEnvelope d := by
  unfold seedErrorEnvelope
  positivity

theorem seedErrorEnvelope_scaled_tendsto :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 12 * seedErrorEnvelope d) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 25
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 := (tendsto_pow_const_mul_const_pow_of_lt_one 25
    (by positivity : 0 ≤ Real.sqrt 15 / 4)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)] : Real.sqrt 15 / 4 < 1)).div_const 4
  have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 24).comp
    tendsto_natCast_atTop_atTop).const_mul 3
  have h4 := tendsto_pow_const_mul_const_pow_of_lt_one 37
    (by positivity : 0 ≤ Real.sqrt 3 / 2)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] : Real.sqrt 3 / 2 < 1)
  convert ((h1.add h2).add h3).add h4 using 1 <;>
    simp only [seedErrorEnvelope, add_zero, zero_div, mul_zero]
  funext d
  dsimp only [Function.comp_def]
  ring

theorem seedErrorEnvelope_eventually_small :
    ∀ᶠ d : ℕ in atTop, seedErrorEnvelope d ≤ 1 / (10000 * (d : ℝ) ^ 12) := by
  have hb := seedErrorEnvelope_scaled_tendsto.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))
  filter_upwards [hb, eventually_ge_atTop 1] with d hd hd1
  have hp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith

theorem seed_errors_le_envelope {d : ℕ} {ρ : ℝ}
    (hvol : volume (ball (0 : Space d) ρ) = d) :
    (d ^ 12 : ℕ) * referenceSmallSetError d ρ + finiteComparisonError d (d ^ 12) ρ ≤
      ENNReal.ofReal (seedErrorEnvelope d) := by
  have hc : ((d ^ 12).choose 2 : ℝ≥0∞) ≤ (d : ℝ≥0∞) ^ 24 := by
    have h := Nat.choose_le_pow (d ^ 12) 2
    rw [← pow_mul] at h
    exact_mod_cast h
  unfold referenceSmallSetError finiteComparisonError
  rw [hvol, ENNReal.toReal_natCast]
  push_cast
  calc
    _ ≤ (d : ℝ≥0∞) ^ 12 * ((1 / 2 : ℝ≥0∞) ^ d * d +
        ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * d / 4 +
        2 * ENNReal.ofReal (Real.exp (-(d : ℝ)))) +
        ((d : ℝ≥0∞) ^ 24 * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * d) +
          (d : ℝ≥0∞) ^ 12 * ENNReal.ofReal (Real.exp (-(d : ℝ)))) := by
      gcongr
    _ = _ := by
      simp (disch := positivity) only [seedErrorEnvelope, ENNReal.ofReal_add,
        ENNReal.ofReal_mul, ENNReal.ofReal_pow,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
      simp only [div_eq_mul_inv]
      ring

/-- The initial error bound holds with one dimension threshold, uniformly
over every admissible comparison radius and every original Poisson law. -/
theorem seed_errors_eventually_small :
    ∀ᶠ d : ℕ in atTop, ∀ ρ : ℝ, volume (ball (0 : Space d) ρ) = d →
      (d ^ 12 : ℕ) * referenceSmallSetError d ρ + finiteComparisonError d (d ^ 12) ρ ≤
        ENNReal.ofReal (1 / (10000 * (d : ℝ) ^ 12)) := by
  filter_upwards [seedErrorEnvelope_eventually_small] with d hd ρ hρ
  exact (seed_errors_le_envelope hρ).trans (ENNReal.ofReal_le_ofReal hd)

theorem seed_curvature_eventually_small :
    ∀ᶠ d : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ → volume (ball (0 : Space d) ρ) = d →
      64 * (d : ℝ) ^ 2 * ((d ^ 12 : ℕ) : ℝ) ^ 2 * ρ ≤ Real.exp ((d : ℝ) / 2) := by
  have ht : Tendsto (fun d : ℕ => Real.exp ((d : ℝ) / 2) / (d : ℝ) ^ 28)
      atTop atTop := by
    convert (tendsto_exp_mul_div_rpow_atTop 28 (1 / 2) (by norm_num)).comp
      tendsto_natCast_atTop_atTop using 1
    funext d
    simp [div_eq_mul_inv, mul_comm]
  filter_upwards [ht.eventually_ge_atTop 32, eventually_ge_atTop 1] with d hd hd1 ρ hρ hv
  have hdim : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hpos : 0 < (d : ℝ) := by linarith
  have hu := comparison_ball_radius_upper (by omega) hρ hv
  have hs : Real.sqrt (d : ℝ) ≤ d := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
  have hρbound : ρ ≤ (d : ℝ) ^ 2 / 2 := by nlinarith
  have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 28)).mp hd
  calc
    _ ≤ 64 * (d : ℝ) ^ 2 * ((d ^ 12 : ℕ) : ℝ) ^ 2 * ((d : ℝ) ^ 2 / 2) := by
      gcongr
    _ = 32 * (d : ℝ) ^ 28 := by push_cast; ring
    _ ≤ _ := hh

/-- A deterministic dimension threshold controlling both original-model
errors and curvature for N=d^12. It depends on no law, obstacle or L. -/
theorem exists_seed_dimension_threshold :
    ∃ D : ℕ, 4 ≤ D ∧ ∀ d ≥ D, ∀ ρ : ℝ, 0 < ρ →
      volume (ball (0 : Space d) ρ) = d →
      64 * (d : ℝ) ^ 2 * ((d ^ 12 : ℕ) : ℝ) ^ 2 * ρ ≤ Real.exp ((d : ℝ) / 2) ∧
      (d ^ 12 : ℕ) * referenceSmallSetError d ρ + finiteComparisonError d (d ^ 12) ρ ≤
        ENNReal.ofReal (1 / (10000 * (d : ℝ) ^ 12)) := by
  have he := seed_errors_eventually_small.and seed_curvature_eventually_small
  obtain ⟨D, hD⟩ := eventually_atTop.mp he
  refine ⟨max D 4, le_max_right _ _, ?_⟩
  intro d hd ρ hρ hv
  have hh := hD d ((le_max_left _ _).trans hd)
  exact ⟨hh.2 ρ hρ hv, hh.1 ρ hv⟩

/-- The initial block at N=d^12, with all scale and error conditions
discharged uniformly in sufficiently large dimension. The only stochastic
premise is the original Poisson count law. -/
theorem annular_initial_block_large_dimension :
    ∃ D : ℕ, 4 ≤ D ∧ ∀ d ≥ D, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (config : Ω → Configuration d), UnitPoissonCountLaw μ config →
      ∀ (start : Space d) (L : ℝ), Real.exp ((d : ℝ) / 2) ≤ L →
      L / 2 ≤ ‖start‖ → ‖start‖ < L →
      ∀ F : Set (Space d), MeasurableSet F → volume F ≤ (1 / 4 : ℝ≥0∞) →
      ENNReal.ofReal (1 / (10000 * (d : ℝ) ^ 12)) ≤
        poissonGreedyLaw μ config start (annularRung L F (d ^ 12)
          (Real.sqrt (((d ^ 12 - 1 : ℕ) : ℝ) *
            poissonDirectionalMoment μ config (inwardUnitVector start) 2 / 8))) := by
  obtain ⟨D, hD4, hD⟩ := exists_seed_dimension_threshold
  refine ⟨D, hD4, ?_⟩
  intro d hd Ω _ μ config hProcess start L hL hzlo hzhi F hF hvF
  have hd4 : 4 ≤ d := hD4.trans hd
  have hdpos : 0 < d := by omega
  obtain ⟨ρ, hρ, hv⟩ := exists_ball_radius_of_volume hdpos
    (M := (d : ℝ)) (by exact_mod_cast hdpos)
  rw [ENNReal.ofReal_natCast] at hv
  obtain ⟨hcurve, herr⟩ := hD d hd ρ hρ hv
  have hN : 2 ≤ d ^ 12 := by
    have hh := le_self_pow (show 1 ≤ d by omega) (show 12 ≠ 0 by norm_num)
    omega
  have hsucc : d ^ 12 - 1 + 1 = d ^ 12 := Nat.sub_add_cancel (by omega)
  have hp := hProcess.annular_initial_block hd4 start (n := d ^ 12 - 1)
    (by omega) hρ hv hzlo hzhi.le (by simpa only [hsucc] using hcurve.trans hL) hF hvF
  rw [hsucc, ← tsub_add_eq_tsub_tsub] at hp
  apply le_trans _ hp
  apply ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top herr)
  calc
    _ ≤ ENNReal.ofReal (1 / (10000 * (d : ℝ) ^ 12)) +
        ENNReal.ofReal (1 / (10000 * (d : ℝ) ^ 12)) := add_le_add le_rfl herr
    _ = ENNReal.ofReal (1 / (5000 * ((d ^ 12 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      ring

/-- The complete quantitative initial rung supplied to the Lemma 5 ladder.
For fixed K, one dimension threshold gives the original-model probability,
the polynomial depth bounds, shell clearance, the correct terminal-time
separation, and room for the smallest next logarithmic scale.
No Brownian or concatenation premise is used in this theorem. -/
theorem annular_initial_block_ladder_seed (K : ℝ) (hK : 1 ≤ K) :
    ∃ D : ℕ, 4 ≤ D ∧ ∀ d ≥ D, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (config : Ω → Configuration d), UnitPoissonCountLaw μ config →
      ∀ (start : Space d) (L : ℝ), Real.exp ((d : ℝ) / 2) ≤ L →
      L / 2 ≤ ‖start‖ → ‖start‖ < L →
      ∀ F : Set (Space d), MeasurableSet F → volume F ≤ (1 / 4 : ℝ≥0∞) →
      let h := initialBlockDepth d (poissonDirectionalMoment μ config (inwardUnitVector start) 2)
      0 < h ∧
      Real.sqrt (Real.exp (-1)) / 8 * (d : ℝ) ^ 5 * Real.sqrt d ≤ h ∧
      h ≤ (d : ℝ) ^ 6 / 4 ∧ K * Real.sqrt d < h / 5 ∧ h < L / d ∧
      d ^ 12 < ⌈(L / d) ^ 2⌉₊ ∧ 4 * (d : ℝ) ^ 12 ≤ h ^ (11 / 5 : ℝ) ∧
      h ^ (-3 : ℝ) ≤ 1 / (10000 * (d : ℝ) ^ 12) ∧
      ENNReal.ofReal (1 / (10000 * (d : ℝ) ^ 12)) ≤
        poissonGreedyLaw μ config start (annularRung L F (d ^ 12) h) := by
  obtain ⟨D₀, hD₀4, hD₀⟩ := annular_initial_block_large_dimension
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp
    ((((initialBlockDepth_eventually_clears_shell K).and
      initialBlock_time_eventually_before_entrance).and initialBlockDepth_eventually_next_duration).and
      initialBlockDepth_eventually_probability_budget)
  refine ⟨max D₀ D₁, hD₀4.trans (le_max_left _ _), ?_⟩
  intro d hd Ω _ μ config hProcess start L hL hzlo hzhi F hF hvF
  have hd₀ : D₀ ≤ d := (le_max_left _ _).trans hd
  have hd₁ : D₁ ≤ d := (le_max_right _ _).trans hd
  have hd4 := hD₀4.trans hd₀
  have hLpos := (Real.exp_pos ((d : ℝ) / 2)).trans_le hL
  have hz : start ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖start‖)
  have he := inwardUnitVector_norm hz
  have hdepth := hProcess.initialBlockDepth_bounds hd4 he
  have hall := hD₁ d hd₁
  have hclear := hall.1.1.1 μ config hProcess _ he
  have htime := hall.1.1.2 L hL
  have hnext := hall.1.2 μ config hProcess _ he
  have hbudget := hall.2 μ config hProcess _ he
  have hp := hD₀ d hd₀ μ config hProcess start L hL hzlo hzhi F hF hvF
  have hpos : 0 < initialBlockDepth d
      (poissonDirectionalMoment μ config (inwardUnitVector start) 2) := by
    have hnn : 0 ≤ K * Real.sqrt (d : ℝ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith
  exact ⟨hpos, hdepth.1, hdepth.2, hclear, hdepth.2.trans_lt htime.1,
    htime.2, hnext, hbudget, hp⟩

end Capacity
