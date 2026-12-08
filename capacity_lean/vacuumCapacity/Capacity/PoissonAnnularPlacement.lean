import Capacity.PoissonLongJumpBound
import Capacity.PoissonJumpScaleAbsorption

/-! Annular placement at the finite last exit, from the original Poisson law
and the two explicitly assumed comparisons. Neither a stopping-time property
of the last exit nor H2 is used. The macroscopic route remains a separate task. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Classical
namespace Capacity
universe u

theorem measurableSet_long_jump {d : ℕ} (N : ℕ) (a : ℝ) :
    MeasurableSet {v : Path d | ∃ n < N, a < dist (v n) (v (n + 1))} := by
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion (fun n ↦ (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const ((measurable_pi_apply n).dist (measurable_pi_apply (n + 1)))))

namespace Parameters

def shortJumpError {d : ℕ} (p : Parameters d) (Cb cb Cc cc varianceHi : ℝ) : ℝ :=
  400 * varianceHi * (d : ℝ) ^ 3 * p.L ^ (-5 / 3 : ℝ) +
    Cb * Real.exp (-(cb / 36) * Real.log p.L ^ 2) + 1 / p.r +
    Cc * Real.exp (-(cc / 72) * Real.log p.L ^ 2)

theorem poisson_long_jump_local_time_simplified
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) {Cb cb Cc cc varianceLo varianceHi : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 ≤ cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc) (hvHi : 0 ≤ varianceHi)
    (hdim : 48 / cc ≤ (d : ℝ))
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (start : Space d) :
    μ.real {ω | ∃ n < ⌊p.r ^ 2 / 2⌋₊,
      p.a < dist (greedyPath (config ω).1 start n) (greedyPath (config ω).1 start (n + 1))} ≤
      p.shortJumpError Cb cb Cc cc varianceHi := by
  rw [(hProcess.greedyPath_hasLaw start).measureReal_eq (measurableSet_long_jump _ _)]
  apply (p.poisson_long_jump_local_time hProcess hp hd ha hCb hCc hcc hdim hBrownian hConcat start).trans
  have hi := p.initial_jump_maximal_term_bound hp ha hvHi
  have hb := mul_le_mul_of_nonneg_left (p.initial_time_log_square_error_bound hp hd hcb) hCb
  have hc := mul_le_mul_of_nonneg_left
    (p.initial_time_log_square_error_bound hp hd (show 0 ≤ cc / 2 by positivity)) hCc
  have hcEq : cc / 2 / 36 = cc / 72 := by ring
  rw [hcEq] at hc
  exact add_le_add (add_le_add (add_le_add hi hb) (p.poisson_jump_void_cost_le_inverse_r hp hd ha)) hc

theorem poisson_lastExit_annular_failure
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) {Cb cb Cc cc varianceLo varianceHi : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 ≤ cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc) (hvHi : 0 ≤ varianceHi)
    (hdim : 48 / cc ≤ (d : ℝ))
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (start : Space d) (A : Set (Space d)) (hstart : start ∈ A)
    {J : ℕ} (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) :
    μ.real {ω | lastExitWithin (greedyPath (config ω).1 start) (p.obstacle A) J ≤ ⌊p.r ^ 2 / 2⌋₊ ∧
      greedyPath (config ω).1 start
        (lastExitWithin (greedyPath (config ω).1 start) (p.obstacle A) J) ∉
          cthickening p.L A \ p.obstacle A} ≤ p.shortJumpError Cb cb Cc cc varianceHi := by
  let := hProcess.isProbabilityMeasure
  have ha0 : 0 ≤ p.a := by
    rw [ha]
    exact div_nonneg (zero_le_one.trans (p.admissible_scale_bounds hp).2.1) (by positivity)
  have haL : p.a ≤ p.L := by
    have hh := (p.chosen_buffer_bounds hp).2.2
    have hL := (p.admissible_scale_bounds hp).2.1
    change p.L / 2 ≤ p.L - p.L / (5 * (d : ℝ)) at hh
    rw [ha]
    linarith
  apply (measureReal_mono ?_).trans
    (p.poisson_long_jump_local_time_simplified hProcess hp hd ha hCb hcb hCc hcc hvHi
      hdim hBrownian hConcat start)
  rintro ω ⟨hN, hbad⟩
  exact lastExitWithin_not_annular_imp_long_step _ A ha0 haL (by simpa using hstart) hJ hN hbad

theorem poisson_lastExit_placement_failure
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) {Cb cb Cc cc varianceLo varianceHi C : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 ≤ cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc) (hvHi : 0 ≤ varianceHi)
    (hdim : 48 / cc ≤ (d : ℝ))
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (hC : 0 ≤ C) (hH1 : H1 (poissonGreedyLaw μ config) p.T C)
    (start : Space d) (A : Set (Space d)) (hstart : start ∈ A)
    (hA : A ⊆ p.enlargedBall) (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {J : ℕ} (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) (hJT : (J : ℝ) < p.T) :
    μ.real {ω | ¬ (⌊p.L ^ (1 / 3 : ℝ)⌋₊ <
        lastExitWithin (greedyPath (config ω).1 start) (p.obstacle A) J ∧
      lastExitWithin (greedyPath (config ω).1 start) (p.obstacle A) J ≤ ⌊p.r ^ 2 / 2⌋₊ ∧
      greedyPath (config ω).1 start
        (lastExitWithin (greedyPath (config ω).1 start) (p.obstacle A) J) ∈
          cthickening p.L A \ p.obstacle A)} ≤
      16 * varianceHi * d * p.L ^ (-5 / 3 : ℝ) +
      Cb * Real.exp (-(cb / 36) * Real.log p.L ^ 2) +
      C * bufferedAvoidanceConstant d * p.r ^ bufferedAvoidanceExponent d +
      p.shortJumpError Cb cb Cc cc varianceHi := by
  let := hProcess.isProbabilityMeasure
  let W := fun ω => greedyPath (config ω).1 start
  let θ := fun ω => lastExitWithin (W ω) (p.obstacle A) J
  let K := ⌊p.L ^ (1 / 3 : ℝ)⌋₊
  let N := ⌊p.r ^ 2 / 2⌋₊
  let lowerBad : Set Ω := {ω | θ ω ≤ K}
  let upperBad : Set Ω := {ω | N < θ ω}
  let annularBad : Set Ω := {ω | θ ω ≤ N ∧ W ω (θ ω) ∉ cthickening p.L A \ p.obstacle A}
  have hKJ := (p.jump_comparison_scale_bounds hp hd ha).1.trans hJ
  have hlow := p.brownian_early_lastExit_lower_tail hp hd ha hCb hvHi hBrownian A start hstart hKJ
  have hlow' : μ.real lowerBad ≤ 16 * varianceHi * d * p.L ^ (-5 / 3 : ℝ) +
      Cb * Real.exp (-(cb / 36) * Real.log p.L ^ 2) := by
    have hSm : MeasurableSet {v : Path d | lastExitWithin v (p.obstacle A) J ≤ K} :=
      measurableSet_Iic.preimage (measurable_lastExitWithin isClosed_cthickening.measurableSet J)
    have hm := (hProcess.greedyPath_hasLaw start).measureReal_eq hSm
    change μ.real lowerBad = _ at hm
    rw [hm]
    exact hlow.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (p.initial_time_log_square_error_bound hp hd hcb) hCb))
  have ha0 : 0 ≤ p.a := by
    rw [ha]
    exact div_nonneg (zero_le_one.trans (p.admissible_scale_bounds hp).2.1) (by positivity)
  have hupp := hProcess.nonheavy_lastExit_upper_tail p hp hH1 start hA hn (p.obstacle A)
    isClosed_cthickening.measurableSet (cthickening_mono (by linarith : p.L - p.a ≤ p.L) A) hJT
  have hupp' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hupp
  have hD : 0 ≤ bufferedAvoidanceConstant d * p.r ^ bufferedAvoidanceExponent d := by
    have hβ := avoidanceExponent_gt_one hp.1
    have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
    unfold bufferedAvoidanceConstant avoidanceScaleConstant thickeningKernelConstant
    positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hD,
    ← mul_assoc] at hupp'
  have hann := p.poisson_lastExit_annular_failure hProcess hp hd ha hCb hcb hCc hcc hvHi
    hdim hBrownian hConcat start A hstart hJ
  have hsub : {ω | ¬ (K < θ ω ∧ θ ω ≤ N ∧ W ω (θ ω) ∈ cthickening p.L A \ p.obstacle A)} ⊆
      (lowerBad ∪ upperBad) ∪ annularBad := by
    intro ω hω
    by_cases hk : K < θ ω
    · by_cases hn' : θ ω ≤ N
      · exact Or.inr ⟨hn', fun hann => hω ⟨hk, hn', hann⟩⟩
      · exact Or.inl (Or.inr (lt_of_not_ge hn'))
    · exact Or.inl (Or.inl (le_of_not_gt hk))
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (measureReal_union_le _ _) le_rfl).trans
      (add_le_add (add_le_add hlow' hupp') hann)))

end Parameters
end Capacity
