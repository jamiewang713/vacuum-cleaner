import Capacity.ConfigurationLawLimits

/-! The full conditional configuration law on the open exterior of the random
swept history. Finite selected windows exhaust this open set. Their exact count
limits and uniqueness of configuration laws give the independent-copy identity.
The explored boundary is deliberately not included in this theorem. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory Filter
open scoped ENNReal Classical Topology

namespace Capacity

set_option maxHeartbeats 800000 in
theorem UnitPoissonCountLaw.open_exterior_inter_event_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) (C : Set (Configuration d)) (hC : MeasurableSet C)
    {B : Set Ω} (hB : MeasurableSet[greedyPrefixInformation config start n] B) :
    μ ({ω | restrictConfiguration (closure (sweptHistory (config ω).1 start n))ᶜ
        (config ω) ∈ C} ∩ B) =
      (μ.prod μ) {p : Ω × Ω |
        restrictConfiguration (closure (sweptHistory (config p.1).1 start n))ᶜ
          (config p.2) ∈ C ∧ p.1 ∈ B} := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let v : Ω → Path d := fun ω => greedyPrefix start n (config ω)
  have hv : Measurable v := (measurable_greedyPrefix start n).comp hc
  have hBm : MeasurableSet B := hv.comap_le _ hB
  let X (ω : Ω) := pathExteriorConfiguration n (v ω) (config ω)
  let Y (p : Ω × Ω) := pathExteriorConfiguration n (v p.1) (config p.2)
  let Xt (t : FreshWindowIndex d) (ω : Ω) :=
    restrictConfiguration (prefixFreshRegion t n (v ω)).1 (config ω)
  let Yt (t : FreshWindowIndex d) (p : Ω × Ω) :=
    restrictConfiguration (prefixFreshRegion t n (v p.1)).1 (config p.2)
  have hX : Measurable X := (measurable_pathExteriorConfiguration n).comp (hv.prodMk hc)
  have hY : Measurable Y := (measurable_pathExteriorConfiguration n).comp
    ((hv.comp measurable_fst).prodMk (hc.comp measurable_snd))
  have hXt (t : FreshWindowIndex d) : Measurable (Xt t) :=
    measurable_selected_restriction freshCandidateWindow
      ((measurable_prefixFreshChoice t n).comp hv) hc
  have hYt (t : FreshWindowIndex d) : Measurable (Yt t) :=
    measurable_selected_restriction freshCandidateWindow
      ((measurable_prefixFreshChoice t n).comp (hv.comp measurable_fst)) (hc.comp measurable_snd)
  have hfinite (t : FreshWindowIndex d) (D : Set (Configuration d)) (hD : MeasurableSet D) :
      μ ({ω | Xt t ω ∈ D} ∩ B) = (μ.prod μ) {p : Ω × Ω | Yt t p ∈ D ∧ p.1 ∈ B} :=
    hProcess.selected_region_inter_event_of_measurable hc hd freshCandidateWindow
      freshCandidateWindow_isOpen start n (fun ω => prefixFreshChoice t n (v ω))
      (measurable_prefixFreshChoice_information config start n t)
      (fun ω => prefixFreshRegion_greedy_disjoint t start n (config ω)) D hD hB
  have hmaps : (μ.restrict B).map X =
      ((μ.prod μ).restrict (Prod.fst ⁻¹' B)).map Y := by
    apply configuration_map_eq_of_countVectors hX hY
    intro s
    let f : Configuration d → (s → ℕ) := fun q E => configurationCount E.1 q
    have hf : Measurable f := measurable_pi_lambda _ (fun E => measurable_configurationCount E.1)
    apply Measure.ext
    intro D hD
    change ((μ.restrict B).map (f ∘ X)) D =
      (((μ.prod μ).restrict (Prod.fst ⁻¹' B)).map (f ∘ Y)) D
    rw [Measure.map_apply (hf.comp hX) hD, Measure.map_apply (hf.comp hY) hD,
      Measure.restrict_apply (hD.preimage (hf.comp hX)),
      Measure.restrict_apply (hD.preimage (hf.comp hY))]
    have hleft : Tendsto (fun t : FreshWindowIndex d => μ ({ω | f (Xt t ω) ∈ D} ∩ B)) atTop
        (𝓝 (μ ({ω | f (X ω) ∈ D} ∩ B))) := by
      apply tendsto_measure_of_eventually_membership
        (fun t => (hD.preimage (hf.comp (hXt t))).inter hBm)
        ((hD.preimage (hf.comp hX)).inter hBm)
      intro ω
      exact (eventually_countVector_prefixFreshRegion n (v ω) (config ω)
        (fun E : s => E.1)).mono (fun t ht => by
          change (f (Xt t ω) ∈ D ∧ ω ∈ B) ↔ (f (X ω) ∈ D ∧ ω ∈ B)
          rw [show f (Xt t ω) = f (X ω) from ht])
    have hright : Tendsto (fun t : FreshWindowIndex d => (μ.prod μ)
        {p : Ω × Ω | f (Yt t p) ∈ D ∧ p.1 ∈ B}) atTop
        (𝓝 ((μ.prod μ) {p : Ω × Ω | f (Y p) ∈ D ∧ p.1 ∈ B})) := by
      apply tendsto_measure_of_eventually_membership
        (fun t => (hD.preimage (hf.comp (hYt t))).inter (hBm.preimage measurable_fst))
        ((hD.preimage (hf.comp hY)).inter (hBm.preimage measurable_fst))
      intro p
      exact (eventually_countVector_prefixFreshRegion n (v p.1) (config p.2)
        (fun E : s => E.1)).mono (fun t ht => by
          change (f (Yt t p) ∈ D ∧ p.1 ∈ B) ↔ (f (Y p) ∈ D ∧ p.1 ∈ B)
          rw [show f (Yt t p) = f (Y p) from ht])
    exact tendsto_nhds_unique hleft (hright.congr (fun t =>
      (hfinite t (f ⁻¹' D) (hD.preimage hf)).symm))
  have heq := congrArg (fun m : Measure (Configuration d) => m C) hmaps
  rw [Measure.map_apply hX hC, Measure.map_apply hY hC,
    Measure.restrict_apply (hC.preimage hX), Measure.restrict_apply (hC.preimage hY)] at heq
  have hh (ω : Ω) : pathHistory (v ω) n = sweptHistory (config ω).1 start n :=
    (pathHistory_frozen (greedyPath (config ω).1 start) n).trans
      (pathHistory_greedyPath (config ω).1 start n)
  simpa only [X, Y, pathExteriorConfiguration, hh, Set.preimage, Set.inter_def,
    Set.mem_ofPred_eq] using heq

/-- Conditional-law identity on the completed product of the original probability
space with an independent copy. All configuration measurability is derived. -/
theorem UnitPoissonCountLaw.open_exterior_inter_event
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) (C : Set (Configuration d)) (hC : MeasurableSet C)
    {B : Set Ω} (hB : MeasurableSet[greedyPrefixInformation config start n] B) :
    μ ({ω | restrictConfiguration (closure (sweptHistory (config ω).1 start n))ᶜ
        (config ω) ∈ C} ∩ B) =
      (μ.completion.prod μ.completion) {p : NullMeasurableSpace Ω μ × NullMeasurableSpace Ω μ |
        restrictConfiguration (closure (sweptHistory (config p.1).1 start n))ᶜ
          (config p.2) ∈ C ∧ p.1 ∈ B} :=
  hProcess.completion.open_exterior_inter_event_of_measurable
    hProcess.configuration_measurable_completion hd start n C hC hB

set_option maxHeartbeats 800000 in
/-- Joint law with the entire revealed prefix. In particular tests may depend
measurably on both that prefix and the exterior configuration. -/
theorem UnitPoissonCountLaw.open_exterior_joint_law_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    μ.map (fun ω => (greedyPrefix start n (config ω),
      pathExteriorConfiguration n (greedyPrefix start n (config ω)) (config ω))) =
    (μ.prod μ).map (fun p : Ω × Ω => (greedyPrefix start n (config p.1),
      pathExteriorConfiguration n (greedyPrefix start n (config p.1)) (config p.2))) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let v : Ω → Path d := fun ω => greedyPrefix start n (config ω)
  have hv : Measurable v := (measurable_greedyPrefix start n).comp hc
  have hleft : Measurable (fun ω => (v ω, pathExteriorConfiguration n (v ω) (config ω))) :=
    hv.prodMk ((measurable_pathExteriorConfiguration n).comp (hv.prodMk hc))
  have hright : Measurable (fun p : Ω × Ω =>
      (v p.1, pathExteriorConfiguration n (v p.1) (config p.2))) :=
    (hv.comp measurable_fst).prodMk ((measurable_pathExteriorConfiguration n).comp
      ((hv.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  change μ.map (fun ω => (v ω, pathExteriorConfiguration n (v ω) (config ω))) =
    (μ.prod μ).map (fun p : Ω × Ω => (v p.1, pathExteriorConfiguration n (v p.1) (config p.2)))
  apply Measure.ext_prod
  intro P C hP hC
  rw [Measure.map_apply hleft (hP.prod hC), Measure.map_apply hright (hP.prod hC)]
  have hB : MeasurableSet[greedyPrefixInformation config start n] (v ⁻¹' P) :=
    hP.preimage (comap_measurable _)
  have h := hProcess.open_exterior_inter_event_of_measurable hc hd start n C hC hB
  have hh (ω : Ω) : pathHistory (v ω) n = sweptHistory (config ω).1 start n :=
    (pathHistory_frozen (greedyPath (config ω).1 start) n).trans
      (pathHistory_greedyPath (config ω).1 start n)
  simpa only [pathExteriorConfiguration, hh, Set.preimage, Set.mem_prod,
    Set.inter_def, Set.mem_ofPred_eq, and_comm] using h

theorem UnitPoissonCountLaw.open_exterior_joint_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    μ.completion.map (fun ω : NullMeasurableSpace Ω μ => (greedyPrefix start n (config ω),
      pathExteriorConfiguration n (greedyPrefix start n (config ω)) (config ω))) =
    (μ.completion.prod μ.completion).map
      (fun p : NullMeasurableSpace Ω μ × NullMeasurableSpace Ω μ =>
        (greedyPrefix start n (config p.1),
          pathExteriorConfiguration n (greedyPrefix start n (config p.1)) (config p.2))) :=
  hProcess.completion.open_exterior_joint_law_of_measurable
    hProcess.configuration_measurable_completion hd start n

end Capacity
