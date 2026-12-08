import Capacity.CommonRouteStrongScale
import Capacity.TerminalClearanceStrongScale

/-! The actual common route and all robust buffered exits coexist on one
event. Its dimension loss can be absorbed by the proved number of exits.
This does not yet perform the cellwise integrated lower comparison. -/

noncomputable section
open MeasureTheory Set
namespace Capacity
universe u

theorem robust_common_route_error_absorption {d : ℕ} {C : ℝ} (hd : 1 ≤ d)
    (hC : C + 12 ≤ (d : ℝ)) :
    3 * Real.exp (-(d : ℝ) ^ 3) ≤ Real.exp (-C * (d : ℝ) ^ 2) / 16 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have hpower : -(d : ℝ) ^ 3 ≤ -C * (d : ℝ) ^ 2 - 12 := by
    nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (d : ℝ))]
  have he : (48 : ℝ) ≤ Real.exp 12 := by
    have h := Real.pow_div_factorial_le_exp (12 : ℝ) (by norm_num) 2
    norm_num at h
    linarith
  have hinv : Real.exp (-(12 : ℝ)) ≤ 1 / 48 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  calc
    _ ≤ 3 * Real.exp (-C * (d : ℝ) ^ 2 - 12) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpower) (by norm_num)
    _ = 3 * Real.exp (-C * (d : ℝ) ^ 2) * Real.exp (-(12 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 3 * Real.exp (-C * (d : ℝ) ^ 2) * (1 / 48) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

theorem Parameters.poisson_robust_common_route_lower
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales)
    (ha : p.a = p.L / (5 * (d : ℝ))) (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    {Cb cb Cc cc varianceLo varianceHi C : ℝ}
    (hCb : 0 < Cb) (hcb : 0 < cb) (hCc : 0 < Cc) (hcc : 0 < cc)
    (hvLo : 0 < varianceLo) (hvLH : varianceLo ≤ varianceHi)
    (hd : commonRouteDimension Cb cb Cc cc varianceLo varianceHi ≤ d)
    (hcost : brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) + 12 ≤ (d : ℝ))
    (hdb : 288 / cb ≤ (d : ℝ)) (hdc : 288 / cc ≤ (d : ℝ))
    (hdM : PlacementBudget d Cb Cc varianceHi C)
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (hC : 0 ≤ C) (hH1 : H1 (poissonGreedyLaw μ config) p.T C)
    (start : Space d) (A : Set (Space d)) (hstart : start ∈ A ∩ Metric.ball p.x (5 * p.r / 4))
    (hA : A ⊆ p.enlargedBall) (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {J : ℕ} (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) (hJT : (J : ℝ) < p.T) :
    Real.exp (-brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) * (d : ℝ) ^ 2) / 16 ≤
      μ.real {ω | greedyPath (config ω).1 start ∈
        p.robustBufferedExitControl A J ∩
          commonCleanerRoute p.x p.r p.R p.localExitTime ⌊2 * p.R ^ 2⌋₊} := by
  let := hProcess.isProbabilityMeasure
  have hdclean : cleanerRouteDimension Cb cb varianceLo varianceHi ≤ d := (le_max_left _ _).trans hd
  have hdroute : brownianRouteDimension (Real.sqrt varianceLo) (Real.sqrt varianceHi) ≤ d :=
    (le_max_left _ _).trans hdclean
  have hdlarge : 3000000 ≤ d := (le_max_left _ _).trans hdroute
  have hroute := poisson_common_cleaner_route_uniform hProcess p hp hCb hcb hCc hcc hvLo hvLH
    hd hscale hBrownian hConcat start hstart.2
  let E : Set Ω := {ω | greedyPath (config ω).1 start ∈
    commonCleanerRoute p.x p.r p.R p.localExitTime ⌊2 * p.R ^ 2⌋₊}
  let F : Set Ω := {ω | greedyPath (config ω).1 start ∉ p.robustBufferedExitControl A J}
  have hE : Real.exp (-brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) * (d : ℝ) ^ 2) / 8 ≤
      μ.real E := by
    have heq := (hProcess.greedyPath_hasLaw start).measureReal_eq
      (measurableSet_commonCleanerRoute p.x p.r p.R p.localExitTime ⌊2 * p.R ^ 2⌋₊)
    change μ.real E = _ at heq
    rw [heq]
    exact hroute
  have hF := p.poisson_robust_buffered_exit_control_strong_scale hProcess hp (by omega) ha hscale
    hCb.le hcb hCc.le hcc (hvLo.trans_le hvLH).le hdb hdc hdM hBrownian hConcat hC hH1
    start A hstart hA hn hJ hJT
  have habs := robust_common_route_error_absorption (by omega : 1 ≤ d) hcost
  have hsub : E \ F ⊆ {ω | greedyPath (config ω).1 start ∈
      p.robustBufferedExitControl A J ∩ commonCleanerRoute p.x p.r p.R p.localExitTime ⌊2 * p.R ^ 2⌋₊} := by
    rintro ω ⟨he, hf⟩
    exact ⟨not_not.mp hf, he⟩
  calc
    _ ≤ μ.real E - μ.real F := by
      change μ.real F ≤ _ at hF
      linarith
    _ ≤ μ.real (E \ F) := le_measureReal_sdiff
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)

theorem Parameters.buffered_exit_count_absorbs_route {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) {C : ℝ}
    (hC : 4 * (C + 5) ≤ (d : ℝ) ^ 2) :
    1 ≤ (p.bufferedExitCount : ℝ) * (Real.exp (-C * (d : ℝ) ^ 2) / 16) := by
  have hcount := p.bufferedExitCount_ge_exp_dim_sq hp hd ha hscale (M := C + 4) (by linarith)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he1 4
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have he : (16 : ℝ) ≤ Real.exp (4 * (d : ℝ) ^ 2) :=
    he4.trans (Real.exp_le_exp.mpr (by linarith))
  have hprod : Real.exp ((C + 4) * (d : ℝ) ^ 2) * (Real.exp (-C * (d : ℝ) ^ 2) / 16) =
      Real.exp (4 * (d : ℝ) ^ 2) / 16 := by
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  calc
    _ ≤ Real.exp (4 * (d : ℝ) ^ 2) / 16 := by linarith
    _ = Real.exp ((C + 4) * (d : ℝ) ^ 2) * (Real.exp (-C * (d : ℝ) ^ 2) / 16) := hprod.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

end Capacity
