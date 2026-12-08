import Capacity.BrownianExitMoments

/-! The upper-exit event is known at the actual capped stopping time.
This discharges the event-measurability premise in Brownian restart. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Capacity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The event that the capped interval exit lands at the upper endpoint
belongs to the stopping-time sigma algebra. -/
theorem brownian_exit_upper_event_known
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun s ↦ B s ω)) (x b : ℝ) (T t : ℝ≥0) :
    MeasurableSet[brownianPast B t]
      ({ω | x + B (brownianIntervalExit B x b T ω) ω = b} ∩
        {ω | brownianIntervalExit B x b T ω ≤ t}) := by
  let τ := brownianIntervalExit B x b T
  have hτ : IsStoppingTime (brownianFiltration hBm)
      (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    intro s
    change MeasurableSet[brownianPast B s]
      {ω | (brownianIntervalExit B x b T ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)}
    simpa only [WithTop.coe_le_coe] using brownianIntervalExit_stopping hcont x b T s
  have hp := StronglyAdapted.isStronglyProgressive_of_continuous
    (brownian_isMartingale hB.toIsPreBrownianReal hBm).stronglyAdapted hcont
  have hm := measurable_stoppedValue hp hτ
  have hA : MeasurableSet[hτ.measurableSpace] {ω | x + B (τ ω) ω = b} := by
    change MeasurableSet[hτ.measurableSpace]
      {ω | x + stoppedValue B (fun ω ↦ (τ ω : WithTop ℝ≥0)) ω = b}
    exact measurableSet_eq_fun (measurable_const.add hm) measurable_const
  have h := hA.2 t
  change MeasurableSet[brownianPast B t]
    ({ω | x + B (τ ω) ω = b} ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}) at h
  simpa only [WithTop.coe_le_coe] using h

end Capacity
