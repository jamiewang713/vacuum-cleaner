import Capacity.TerminalClearance
import Capacity.BufferedExitStrongScale

/-! Summing the terminal H1 error over all local candidate split times is
harmless on the strong scale. The actual buffered-exit event can also include
late absolute-time clearance with one additional H1 error, independent of
the number of exit levels. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Capacity.Parameters
universe u

theorem terminal_total_error_strong_scale {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) {C : ℝ}
    (hCd : C ≤ Real.exp ((d : ℝ) ^ 2)) : C * p.r ^ (-(d : ℝ) / 16) ≤ Real.exp (-(d : ℝ) ^ 3) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hlr := Real.log_le_log (Real.exp_pos _) hscale
  rw [Real.log_exp] at hlr
  have hdecay : p.r ^ (-(d : ℝ) / 16) ≤ Real.exp (-(d : ℝ) ^ 6 / 16) := by
    rw [Real.rpow_def_of_pos hr]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlr (show 0 ≤ (d : ℝ) by positivity)]
  have hd23 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := pow_le_pow_right₀ hd1 (by decide)
  have hd3 : (32 : ℝ) ≤ (d : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (show (4 : ℝ) ≤ d by linarith) 3
    norm_num at h
    linarith
  calc
    _ ≤ Real.exp ((d : ℝ) ^ 2) * Real.exp (-(d : ℝ) ^ 6 / 16) :=
      mul_le_mul hCd hdecay (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((d : ℝ) ^ 2 - (d : ℝ) ^ 6 / 16) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hd3 (show 0 ≤ (d : ℝ) ^ 3 by positivity)]

def robustBufferedExitControl {d : ℕ} (p : Parameters d) (A : Set (Space d))
    (J : ℕ) : Set (Path d) := p.bufferedExitControl A J ∩ (p.bufferedClearanceFailure A)ᶜ

theorem poisson_robust_buffered_exit_control_strong_scale
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    {Cb cb Cc cc varianceLo varianceHi C : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc) (hvHi : 0 ≤ varianceHi)
    (hdb : 288 / cb ≤ (d : ℝ)) (hdc : 288 / cc ≤ (d : ℝ))
    (hdM : PlacementBudget d Cb Cc varianceHi C)
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (hC : 0 ≤ C) (hH1 : H1 (poissonGreedyLaw μ config) p.T C)
    (start : Space d) (A : Set (Space d)) (hstart : start ∈ A ∩ Metric.ball p.x (5 * p.r / 4))
    (hA : A ⊆ p.enlargedBall) (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {J : ℕ} (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) (hJT : (J : ℝ) < p.T) :
    μ.real {ω | greedyPath (config ω).1 start ∉ p.robustBufferedExitControl A J} ≤
      3 * Real.exp (-(d : ℝ) ^ 3) := by
  let := hProcess.isProbabilityMeasure
  let := hProcess.greedyLaw_isProbabilityMeasure start
  let W := fun ω => greedyPath (config ω).1 start
  have hbase := p.poisson_buffered_exit_control_strong_scale hProcess hp hd ha hscale
    hCb hcb hCc hcc hvHi hdb hdc hdM hBrownian hConcat hC hH1 start A hstart hA hn hJ hJT
  have hCd : C ≤ Real.exp ((d : ℝ) ^ 2) := hdM.spatial
  have herr : C * p.r ^ (-(d : ℝ) / 8) ≤ Real.exp (-(d : ℝ) ^ 3) := by
    apply le_trans _ (p.terminal_total_error_strong_scale hp hd hscale hCd)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (p.admissible_scale_bounds hp).1 (by
        have hdR : (0 : ℝ) ≤ d := by positivity
        linarith)) hC
  have hlate : μ.real {ω | W ω ∈ p.bufferedClearanceFailure A} ≤ Real.exp (-(d : ℝ) ^ 3) := by
    have hm := (hProcess.greedyPath_hasLaw start).measureReal_eq (p.bufferedClearanceFailure_measurable A)
    change μ.real {ω | W ω ∈ p.bufferedClearanceFailure A} =
      (poissonGreedyLaw μ config start).real (p.bufferedClearanceFailure A) at hm
    rw [hm]
    have hb := p.buffered_nonheavy_avoidance_uniform hp hd hC hH1 start hA hn
    have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh.trans herr
  have hsub : {ω | W ω ∉ p.robustBufferedExitControl A J} ⊆
      {ω | W ω ∉ p.bufferedExitControl A J} ∪ {ω | W ω ∈ p.bufferedClearanceFailure A} := by
    intro ω hω
    by_cases hc : W ω ∈ p.bufferedExitControl A J
    · exact Or.inr (by by_contra hh; exact hω ⟨hc, hh⟩)
    · exact Or.inl hc
  have h := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hbase hlate))
  linarith

end Capacity.Parameters
