import Capacity.PoissonAnnularPlacement
import Capacity.EarlierLastExit
import Capacity.BrownianLocality

/-! The local annular endpoint needed by Lemma 12. This closes its initial
geometry, while leaving the macroscopic suffix and its clearance unasserted. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Parameters
universe u

def localAnnularPlacementEvent {d : ℕ} (p : Parameters d) (A : Set (Space d)) (J : ℕ) : Set (Path d) :=
  {v | ⌊p.L ^ (1 / 3 : ℝ)⌋₊ < lastExitWithin v (p.obstacle A) J ∧
    lastExitWithin v (p.obstacle A) J ≤ p.localExitTime ∧
    v (lastExitWithin v (p.obstacle A) J) ∈ cthickening p.L A \ p.obstacle A ∧
    v (lastExitWithin v (p.obstacle A) J) ∈ ball p.x (2 * p.r)}

def localPlacementError {d : ℕ} (p : Parameters d) (Cb cb Cc cc varianceHi C : ℝ) : ℝ :=
  16 * varianceHi * d * p.L ^ (-5 / 3 : ℝ) +
    Cb * Real.exp (-(cb / 36) * Real.log p.L ^ 2) + C * p.r ^ (-(d : ℝ) / 8) +
    p.shortJumpError Cb cb Cc cc varianceHi +
    (4 * varianceHi * d * p.r ^ (-1 / 2 : ℝ) + Cb * Real.exp (-cb * Real.log p.r ^ 2))

theorem poisson_local_annular_placement_failure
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
    (start : Space d) (A : Set (Space d)) (hstart : start ∈ A ∩ p.localBall)
    (hA : A ⊆ p.enlargedBall) (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {J : ℕ} (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) (hJT : (J : ℝ) < p.T) :
    μ.real {ω | greedyPath (config ω).1 start ∉ p.localAnnularPlacementEvent A J} ≤
      p.localPlacementError Cb cb Cc cc varianceHi C := by
  let := hProcess.isProbabilityMeasure
  let := hProcess.greedyLaw_isProbabilityMeasure start
  let W := fun ω => greedyPath (config ω).1 start
  let θ := fun ω => lastExitWithin (W ω) (p.obstacle A) J
  let lowerBad : Set Ω := {ω | θ ω ≤ ⌊p.L ^ (1 / 3 : ℝ)⌋₊}
  let upperBad : Set Ω := {ω | p.localExitTime < θ ω}
  let annularBad : Set Ω := {ω | θ ω ≤ ⌊p.r ^ 2 / 2⌋₊ ∧
    W ω (θ ω) ∉ cthickening p.L A \ p.obstacle A}
  let localBad : Set Ω := {ω | ∃ k ≤ p.localExitTime, W ω k ∉ ball p.x (2 * p.r)}
  obtain ⟨_, _, _, hNhalf, hKN, _⟩ := p.localExitTime_bounds hp
  have hNJ := hNhalf.trans hJ
  have hlow : μ.real lowerBad ≤ 16 * varianceHi * d * p.L ^ (-5 / 3 : ℝ) +
      Cb * Real.exp (-(cb / 36) * Real.log p.L ^ 2) := by
    have hSm : MeasurableSet {v : Path d | lastExitWithin v (p.obstacle A) J ≤ ⌊p.L ^ (1 / 3 : ℝ)⌋₊} :=
      measurableSet_Iic.preimage (measurable_lastExitWithin isClosed_cthickening.measurableSet J)
    rw [(hProcess.greedyPath_hasLaw start).measureReal_eq hSm]
    exact (p.brownian_early_lastExit_lower_tail hp hd ha hCb hvHi hBrownian A start hstart.1
      (hKN.trans hNJ)).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (p.initial_time_log_square_error_bound hp hd hcb) hCb))
  have ha0 : 0 ≤ p.a := by
    rw [ha]
    exact div_nonneg (zero_le_one.trans (p.admissible_scale_bounds hp).2.1) (by positivity)
  have hupp : μ.real upperBad ≤ C * p.r ^ (-(d : ℝ) / 8) := by
    have hSm : MeasurableSet {v : Path d | p.localExitTime < lastExitWithin v (p.obstacle A) J} :=
      measurableSet_lt measurable_const (measurable_lastExitWithin isClosed_cthickening.measurableSet J)
    rw [(hProcess.greedyPath_hasLaw start).measureReal_eq hSm]
    exact p.nonheavy_earlier_lastExit_upper_tail hp hd hC hH1 start hA hn (p.obstacle A)
      (cthickening_mono (by linarith : p.L - p.a ≤ p.L) A) hNJ hJT
  have hann := p.poisson_lastExit_annular_failure hProcess hp hd ha hCb hcb hCc hcc hvHi
    hdim hBrownian hConcat start A hstart.1 hJ
  have hlocal := p.poisson_locality_before_earlier_exit hProcess hp hCb hcb hvHi hBrownian start hstart.2
  have hsub : {ω | W ω ∉ p.localAnnularPlacementEvent A J} ⊆
      ((lowerBad ∪ upperBad) ∪ annularBad) ∪ localBad := by
    intro ω hω
    by_cases hk : ⌊p.L ^ (1 / 3 : ℝ)⌋₊ < θ ω
    · by_cases hn' : θ ω ≤ p.localExitTime
      · by_cases hann' : W ω (θ ω) ∈ cthickening p.L A \ p.obstacle A
        · exact Or.inr ⟨θ ω, hn', fun hloc => hω ⟨hk, hn', hann', hloc⟩⟩
        · exact Or.inl (Or.inr ⟨hn'.trans hNhalf, hann'⟩)
      · exact Or.inl (Or.inl (Or.inr (lt_of_not_ge hn')))
    · exact Or.inl (Or.inl (Or.inl (le_of_not_gt hk)))
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (measureReal_union_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl).trans
  exact add_le_add (add_le_add (add_le_add hlow hupp) hann) hlocal

end Capacity.Parameters
