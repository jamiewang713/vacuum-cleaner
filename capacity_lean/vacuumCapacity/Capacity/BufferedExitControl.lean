import Capacity.PoissonSquareRootJump
import Capacity.BufferedExitLadder
import Capacity.LocalAnnularPlacement

/-! One original-model event controls every buffered last-exit level.
The error has no factor equal to the number of levels. The event supplies
the early suffix margin, but not the macroscopic route or late horizon. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Parameters
universe u

def bufferedExitControl {d : ℕ} (p : Parameters d) (A : Set (Space d)) (J : ℕ) : Set (Path d) :=
  {v | ⌊p.L ^ (1 / 3 : ℝ)⌋₊ < lastExitWithin v (p.obstacle A) J ∧
    lastExitWithin v (cthickening p.L A) J ≤ p.localExitTime ∧
    (∀ n < ⌊p.r ^ 2 / 2⌋₊, dist (v n) (v (n + 1)) ≤ Real.sqrt p.L) ∧
    (∀ k ≤ p.localExitTime, v k ∈ ball p.x (2 * p.r))}

def bufferedExitError {d : ℕ} (p : Parameters d) (Cb cb Cc cc varianceHi C : ℝ) : ℝ :=
  16 * varianceHi * d * p.L ^ (-5 / 3 : ℝ) +
    Cb * Real.exp (-(cb / 36) * Real.log p.L ^ 2) + C * p.r ^ (-(d : ℝ) / 8) +
    p.sqrtJumpError Cb cb Cc cc varianceHi +
    (4 * varianceHi * d * p.r ^ (-1 / 2 : ℝ) + Cb * Real.exp (-cb * Real.log p.r ^ 2))

theorem bufferedExitControl_level {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (ha : p.a = p.L / (5 * (d : ℝ)))
    (v : Path d) (A : Set (Space d)) {J : ℕ} (hstart : v 0 ∈ A)
    (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) (hcontrol : v ∈ p.bufferedExitControl A J)
    {c : ℝ} (hc : p.L - p.a / 2 ≤ c) (hcL : c + Real.sqrt p.L ≤ p.L) :
    ⌊p.L ^ (1 / 3 : ℝ)⌋₊ < lastExitWithin v (cthickening c A) J ∧
    lastExitWithin v (cthickening c A) J ≤ p.localExitTime ∧
    v (lastExitWithin v (cthickening c A) J) ∈ cthickening p.L A \ p.obstacle A ∧
    v (lastExitWithin v (cthickening c A) J) ∈ ball p.x (2 * p.r) ∧
    (∀ k : ℕ, lastExitWithin v (cthickening c A) J ≤ k → k ≤ J →
      ∀ z : Space d, dist (v k) z ≤ p.a / 4 →
        ENNReal.ofReal (p.a / 4) < infEDist z (p.obstacle A)) := by
  obtain ⟨hlow, hupp, hstep, hlocal⟩ := hcontrol
  have ha0 : 0 ≤ p.a := by rw [ha]; exact (p.chosen_buffer_bounds hp).1.le
  have haL : p.a ≤ p.L := by
    have hh := (p.chosen_buffer_bounds hp).2.2
    change p.L / 2 ≤ p.L - p.L / (5 * (d : ℝ)) at hh
    rw [ha]
    linarith [zero_le_one.trans (p.admissible_scale_bounds hp).2.1]
  have hmlo := lastExitWithin_mono v (cthickening_mono (by linarith : p.L - p.a ≤ c) A) J
  have hmhi := lastExitWithin_mono v
    (cthickening_mono (by linarith [Real.sqrt_nonneg p.L] : c ≤ p.L) A) J
  have htime := hmhi.trans hupp
  have hNhalf := (p.localExitTime_bounds hp).2.2.2.1
  refine ⟨hlow.trans_le hmlo, htime, ?_, hlocal _ htime, ?_⟩
  · exact buffered_lastExit_annular_endpoint v A ha0 haL (Real.sqrt_nonneg _) hc hcL
      hstart (htime.trans hNhalf) hJ hstep
  · intro k hk hkJ z hz
    exact buffered_lastExit_clearance v A ha0 haL hc hk hkJ hz

theorem poisson_buffered_exit_control_failure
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
    (start : Space d) (A : Set (Space d)) (hstart : start ∈ A ∩ ball p.x (5 * p.r / 4))
    (hA : A ⊆ p.enlargedBall) (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {J : ℕ} (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) (hJT : (J : ℝ) < p.T) :
    μ.real {ω | greedyPath (config ω).1 start ∉ p.bufferedExitControl A J} ≤
      p.bufferedExitError Cb cb Cc cc varianceHi C := by
  let := hProcess.isProbabilityMeasure
  let := hProcess.greedyLaw_isProbabilityMeasure start
  let W := fun ω => greedyPath (config ω).1 start
  let lowerBad : Set Ω := {ω | lastExitWithin (W ω) (p.obstacle A) J ≤ ⌊p.L ^ (1 / 3 : ℝ)⌋₊}
  let upperBad : Set Ω := {ω | p.localExitTime < lastExitWithin (W ω) (cthickening p.L A) J}
  let jumpBad : Set Ω := {ω | ∃ n < ⌊p.r ^ 2 / 2⌋₊, Real.sqrt p.L < dist (W ω n) (W ω (n + 1))}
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
  have hupp : μ.real upperBad ≤ C * p.r ^ (-(d : ℝ) / 8) := by
    have hSm : MeasurableSet {v : Path d | p.localExitTime < lastExitWithin v (cthickening p.L A) J} :=
      measurableSet_lt measurable_const (measurable_lastExitWithin isClosed_cthickening.measurableSet J)
    rw [(hProcess.greedyPath_hasLaw start).measureReal_eq hSm]
    exact p.nonheavy_earlier_lastExit_upper_tail hp hd hC hH1 start hA hn
      (cthickening p.L A) (Subset.rfl) hNJ hJT
  have hjump := p.poisson_sqrt_jump_local_time hProcess hp hd ha hCb hcb hCc hcc hvHi
    hdim hBrownian hConcat start
  have hlocal := p.poisson_locality_before_earlier_exit_enlarged_start hProcess hp hCb hcb hvHi hBrownian start hstart.2
  have hsub : {ω | W ω ∉ p.bufferedExitControl A J} ⊆ ((lowerBad ∪ upperBad) ∪ jumpBad) ∪ localBad := by
    intro ω hω
    by_contra hnmem
    have hl : ⌊p.L ^ (1 / 3 : ℝ)⌋₊ < lastExitWithin (W ω) (p.obstacle A) J := by
      by_contra hh
      exact hnmem (Or.inl (Or.inl (Or.inl (le_of_not_gt hh))))
    have hu : lastExitWithin (W ω) (cthickening p.L A) J ≤ p.localExitTime := by
      by_contra hh
      exact hnmem (Or.inl (Or.inl (Or.inr (lt_of_not_ge hh))))
    apply hω
    refine ⟨hl, hu, ?_, ?_⟩
    · intro n hn'
      by_contra hh
      exact hnmem (Or.inl (Or.inr ⟨n, hn', lt_of_not_ge hh⟩))
    · intro k hk
      by_contra hh
      exact hnmem (Or.inr ⟨k, hk, hh⟩)
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (measureReal_union_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl).trans
  exact add_le_add (add_le_add (add_le_add hlow hupp) hjump) hlocal

end Capacity.Parameters
