import Capacity.DemonUnexplored

/-! The untouched-window law with independent external randomization.
Prefix tests may jointly depend on the seed and the entire exploration record. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem UnitPoissonCountLaw.demon_randomized_inside_inter_untouched_prefix
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (F : PoissonWindow d) (hF : IsOpen F.1) (start : Space d) (n : ℕ)
    (C : Set (Configuration d)) (hC : MeasurableSet C)
    {P : Set (E × Demon.Record d)} (hP : MeasurableSet P) :
    (ν.prod μ) {p : E × Ω |
      restrictConfiguration F.1 (config p.2) ∈ C ∧
      Disjoint F.1 (Demon.swept (config p.2).1 π p.1 start n) ∧
      (p.1, Demon.observedRecord π p.1 start n (config p.2)) ∈ P} =
    μ {ω | restrictConfiguration F.1 (config ω) ∈ C} *
      (ν.prod μ) {p : E × Ω |
        Disjoint F.1 (Demon.swept (config p.2).1 π p.1 start n) ∧
        (p.1, Demon.observedRecord π p.1 start n (config p.2)) ∈ P} := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hr : Measurable (fun p : E × Ω =>
      Demon.record (config p.2).1 π p.1 start n) :=
    (Demon.measurable_record π hD start n).comp
      ((hc.comp measurable_snd).prodMk measurable_fst)
  have hv : Measurable (fun p : E × Ω =>
      (p.1, Demon.observedRecord π p.1 start n (config p.2))) :=
    measurable_fst.prodMk ((Demon.measurable_observed n).comp hr)
  have hQ : MeasurableSet {p : E × Ω |
      Disjoint F.1 (Demon.swept (config p.2).1 π p.1 start n) ∧
      (p.1, Demon.observedRecord π p.1 start n (config p.2)) ∈ P} :=
    ((Demon.measurableSet_disjoint_history F.2.1 n).preimage hr).inter (hP.preimage hv)
  have hA : MeasurableSet {p : E × Ω |
      restrictConfiguration F.1 (config p.2) ∈ C} :=
    hC.preimage ((measurable_restrictConfiguration F.1 F.2.1).comp
      (hc.comp measurable_snd))
  have hAQ : MeasurableSet {p : E × Ω |
      restrictConfiguration F.1 (config p.2) ∈ C ∧
      Disjoint F.1 (Demon.swept (config p.2).1 π p.1 start n) ∧
      (p.1, Demon.observedRecord π p.1 start n (config p.2)) ∈ P} := hA.inter hQ
  rw [Measure.prod_apply hAQ, Measure.prod_apply hQ,
    ← lintegral_const_mul' _ _ (measure_ne_top μ _)]
  apply lintegral_congr
  intro e
  exact hProcess.demon_inside_inter_untouched_prefix hd π hD e F hF start n C hC
    (hP.preimage measurable_prodMk_left)

end Capacity
