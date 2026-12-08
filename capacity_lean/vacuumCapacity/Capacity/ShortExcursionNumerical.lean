import Capacity.ShortExcursionTruncation

/-! The short confinement estimate with all probability terms replaced by
explicit numerical bounds derived from the original Poisson law. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical

namespace Capacity

def shortBlockProbability (L : ℕ) : ℝ := (1 / 536 : ℝ) ^ L / 2

theorem shortBlockProbability_pos (L : ℕ) : 0 < shortBlockProbability L := by
  unfold shortBlockProbability; positivity

def shortLongJumpCost (d n : ℕ) (ρ : ℝ) : ℝ≥0∞ :=
  n * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal))

def shortEnvelopeCost (d n : ℕ) (C ρ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ) * 5 ^ d * Real.exp (-C * d / 8)) + shortLongJumpCost d n ρ

theorem UnitPoissonCountLaw.short_confinement_numerical_lower
    {d n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config)
    {r a C K ρ : ℝ} (hd : 4 ≤ d) (ha : 0 < a) (hr : r = (d : ℝ) * a)
    (hC : 0 < C) (hK : C + 2 < K) (hρ : 0 < ρ) (hρd : ρ ^ 2 ≤ d)
    (htime : (n : ℝ) ≤ a ^ 2) {L q m : ℕ} (hq : 0 < q) (hn : n = L * q + m)
    (hthreshold : (K + C) * a ≤
      (L : ℝ) * Real.sqrt ((q : ℝ) * (Real.exp (-1) * Real.log 2 / 16) / 2))
    {z e : Space d} (he : ‖e‖ = 1) (halign : z = ‖z‖ • e)
    (hzlo : r / 2 ≤ ‖z‖) (hzhi : ‖z‖ < r) :
    ENNReal.ofReal (K * a) *
        (ENNReal.ofReal (shortBlockProbability L) - shortLongJumpCost d n ρ) /
        (ENNReal.ofReal ρ * n) - shortEnvelopeCost d n C ρ - finiteComparisonError d n ρ ≤
      poissonGreedyLaw μ config z (shortBallExcursion 0 r n) := by
  have hep := hProcess.shortEndpointMass_lower (ρ := ρ) hd he ha hC.le htime hq hn hthreshold
  have heq : ENNReal.ofReal (shortBlockProbability L) =
      ENNReal.ofReal (1 / 536 : ℝ) ^ L * ENNReal.ofReal (1 / 2 : ℝ) := by
    unfold shortBlockProbability
    rw [show (1 / 536 : ℝ) ^ L / 2 = (1 / 536 : ℝ) ^ L * (1 / 2) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
  rw [← heq] at hep
  have henv := hProcess.reference_norm_failure_le (n := n) (by omega) hρ.le hρd hC z
  have h := hProcess.short_confinement_finite_lower (by omega) ha hr hC.le hK hρ htime
    halign hzlo hzhi
  apply le_trans _ h
  apply tsub_le_tsub_right
  apply tsub_le_tsub
  · exact ENNReal.div_le_div_right (mul_le_mul' le_rfl hep) _
  · exact henv

/-- A directly usable c/r bound. All premises in addition to the original
Poisson model are explicit deterministic numerical inequalities. -/
theorem UnitPoissonCountLaw.short_confinement_of_numerical_budget
    {d n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config)
    {r a C K ρ c : ℝ} (hd : 4 ≤ d) (ha : 0 < a) (hr : r = (d : ℝ) * a)
    (hC : 0 < C) (hK : C + 2 < K) (hρ : 0 < ρ) (hρd : ρ ^ 2 ≤ d)
    (htime : (n : ℝ) ≤ a ^ 2) {L q m : ℕ} (hq : 0 < q) (hn : n = L * q + m)
    (hthreshold : (K + C) * a ≤
      (L : ℝ) * Real.sqrt ((q : ℝ) * (Real.exp (-1) * Real.log 2 / 16) / 2))
    (hbudget : ENNReal.ofReal (c / r) + shortEnvelopeCost d n C ρ + finiteComparisonError d n ρ ≤
      ENNReal.ofReal (K * a) *
        (ENNReal.ofReal (shortBlockProbability L) - shortLongJumpCost d n ρ) /
        (ENNReal.ofReal ρ * n))
    {z e : Space d} (he : ‖e‖ = 1) (halign : z = ‖z‖ • e)
    (hzlo : r / 2 ≤ ‖z‖) (hzhi : ‖z‖ < r) :
    ENNReal.ofReal (c / r) ≤ poissonGreedyLaw μ config z (shortBallExcursion 0 r n) := by
  apply le_trans _ (hProcess.short_confinement_numerical_lower hd ha hr hC hK hρ hρd htime
    hq hn hthreshold he halign hzlo hzhi)
  have henv : shortEnvelopeCost d n C ρ ≠ ∞ := by
    unfold shortEnvelopeCost shortLongJumpCost; finiteness
  have hfin : finiteComparisonError d n ρ ≠ ∞ := by
    unfold finiteComparisonError
    exact ENNReal.add_ne_top.mpr ⟨by finiteness, by finiteness⟩
  apply ENNReal.le_sub_of_add_le_right hfin
  apply ENNReal.le_sub_of_add_le_right henv
  simpa [add_assoc, add_comm, add_left_comm] using hbudget

theorem UnitPoissonCountLaw.short_central_confinement_lower
    {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config)
    {r a C ρ : ℝ} (hd : 4 ≤ d) (ha : 0 < a) (hr : r = (d : ℝ) * a)
    (hC : 0 < C) (hdC : 16 * C ≤ d) (hρ : 0 < ρ) (hρd : ρ ^ 2 ≤ d)
    (htime : (n : ℝ) ≤ a ^ 2) {z : Space d} (hz : ‖z‖ < r / 2) :
    1 - shortEnvelopeCost d n C ρ - finiteComparisonError d n ρ ≤
      poissonGreedyLaw μ config z (shortBallExcursion 0 r n) := by
  have := hProcess.firstJumpLaw_probability
  let ν := iidReferencePathLaw (poissonFirstJumpLaw μ config) z n
  have := iidReferencePathLaw_probability (poissonFirstJumpLaw μ config) z n
  have hcover : univ ⊆ shortBallExcursion (0 : Space d) r n ∪ shortNormFailure z C n := by
    intro v _
    by_cases hb : v ∈ shortNormFailure z C n
    · exact Or.inr hb
    · left
      exact shortBallExcursion_of_central_envelope hd ha hr hC.le hdC htime hz
        (fun k hk => le_of_not_gt (fun h => hb ⟨k, hk, h⟩))
  have hh : 1 ≤ ν (shortBallExcursion 0 r n) + ν (shortNormFailure z C n) := by
    simpa using (measure_mono (μ := ν) hcover).trans (measure_union_le _ _)
  have henv := hProcess.reference_norm_failure_le (n := n) (by omega) hρ.le hρd hC z
  have hl : 1 - shortEnvelopeCost d n C ρ ≤ ν (shortBallExcursion 0 r n) := by
    apply tsub_le_iff_right.mpr
    exact hh.trans (add_le_add le_rfl henv)
  apply (tsub_le_tsub_right hl _).trans
  exact hProcess.capped_reference_event_lower (by omega) z n hρ
    (measurableSet_shortBallExcursion 0 r n) (measurableSet_shortBallExcursion 0 r n)
    (shortBallExcursion_freeze 0 r n) (fun _ _ _ h => h)

end Capacity
