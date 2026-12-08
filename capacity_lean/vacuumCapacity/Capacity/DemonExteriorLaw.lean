import Capacity.DemonSelectedRegion

/-! The conditional configuration law on the full open exterior of the demon's
random swept history. The observation includes the independent seed and every
completed search. Finite selected windows exhaust the exterior. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory Filter
open scoped ENNReal Classical Topology

namespace Capacity

set_option maxHeartbeats 800000 in
theorem UnitPoissonCountLaw.demon_open_exterior_inter_event
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) (C : Set (Configuration d)) (hC : MeasurableSet C)
    {B : Set (E × Ω)} (hB : MeasurableSet[Demon.processInformation config π start n] B) :
    (ν.prod μ) ({p : E × Ω |
      restrictConfiguration (closure (Demon.swept (config p.2).1 π p.1 start n))ᶜ
        (config p.2) ∈ C} ∩ B) =
    ((ν.prod μ).prod μ) {p : (E × Ω) × Ω |
      restrictConfiguration (closure (Demon.swept (config p.1.2).1 π p.1.1 start n))ᶜ
        (config p.2) ∈ C ∧ p.1 ∈ B} := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let M := ν.prod μ
  let v : E × Ω → Demon.Record d := fun p => (Demon.observation config π start n p).2
  have hv : Measurable v := measurable_snd.comp
    (Demon.measurable_observation hc π hD start n)
  have hBm : MeasurableSet B :=
    (Demon.measurable_observation hc π hD start n).comap_le _ hB
  let X := fun p : E × Ω => Demon.exteriorConfiguration n (v p) (config p.2)
  let Y := fun p : (E × Ω) × Ω => Demon.exteriorConfiguration n (v p.1) (config p.2)
  let Xt (t : FreshWindowIndex d) := fun p : E × Ω =>
    restrictConfiguration (Demon.freshRegion t n (v p)).1 (config p.2)
  let Yt (t : FreshWindowIndex d) := fun p : (E × Ω) × Ω =>
    restrictConfiguration (Demon.freshRegion t n (v p.1)).1 (config p.2)
  have hX : Measurable X := (Demon.measurable_exteriorConfiguration n).comp
    (hv.prodMk (hc.comp measurable_snd))
  have hY : Measurable Y := (Demon.measurable_exteriorConfiguration n).comp
    ((hv.comp measurable_fst).prodMk (hc.comp measurable_snd))
  have hXt (t : FreshWindowIndex d) : Measurable (Xt t) :=
    measurable_selected_restriction freshCandidateWindow
      ((Demon.measurable_freshChoice t n).comp hv) (hc.comp measurable_snd)
  have hYt (t : FreshWindowIndex d) : Measurable (Yt t) :=
    measurable_selected_restriction freshCandidateWindow
      ((Demon.measurable_freshChoice t n).comp (hv.comp measurable_fst)) (hc.comp measurable_snd)
  have hh (p : E × Ω) :
      Demon.history (v p) n = Demon.swept (config p.2).1 π p.1 start n :=
    Demon.history_observed n _
  have hfinite (t : FreshWindowIndex d) (A : Set (Configuration d))
      (hA : MeasurableSet A) :
      M ({p | Xt t p ∈ A} ∩ B) =
        (M.prod μ) {p : (E × Ω) × Ω | Yt t p ∈ A ∧ p.1 ∈ B} := by
    apply hProcess.demon_selected_region_inter_event hc hd ν π hD
      freshCandidateWindow freshCandidateWindow_isOpen start n
      (fun p => Demon.freshChoice t n (v p))
    · exact (Demon.measurable_freshChoice t n).comp
        (measurable_snd.comp (comap_measurable (Demon.observation config π start n)))
    · intro p
      rw [← hh p]
      exact Demon.freshRegion_disjoint t n (v p)
    · exact hA
    · exact hB
  have hmaps : (M.restrict B).map X =
      ((M.prod μ).restrict (Prod.fst ⁻¹' B)).map Y := by
    apply configuration_map_eq_of_countVectors hX hY
    intro s
    let f : Configuration d → (s → ℕ) := fun q F => configurationCount F.1 q
    have hf : Measurable f := measurable_pi_lambda _ (fun F => measurable_configurationCount F.1)
    apply Measure.ext
    intro A hA
    change ((M.restrict B).map (f ∘ X)) A =
      (((M.prod μ).restrict (Prod.fst ⁻¹' B)).map (f ∘ Y)) A
    rw [Measure.map_apply (hf.comp hX) hA, Measure.map_apply (hf.comp hY) hA,
      Measure.restrict_apply (hA.preimage (hf.comp hX)),
      Measure.restrict_apply (hA.preimage (hf.comp hY))]
    have hleft : Tendsto (fun t : FreshWindowIndex d => M ({p | f (Xt t p) ∈ A} ∩ B))
        atTop (𝓝 (M ({p | f (X p) ∈ A} ∩ B))) := by
      apply tendsto_measure_of_eventually_membership
        (fun t => (hA.preimage (hf.comp (hXt t))).inter hBm)
        ((hA.preimage (hf.comp hX)).inter hBm)
      intro p
      exact (Demon.eventually_countVector_freshRegion n (v p) (config p.2)
        (fun F : s => F.1)).mono (fun t ht => by
          change (f (Xt t p) ∈ A ∧ p ∈ B) ↔ (f (X p) ∈ A ∧ p ∈ B)
          rw [show f (Xt t p) = f (X p) from ht])
    have hright : Tendsto (fun t : FreshWindowIndex d => (M.prod μ)
        {p : (E × Ω) × Ω | f (Yt t p) ∈ A ∧ p.1 ∈ B}) atTop
        (𝓝 ((M.prod μ) {p : (E × Ω) × Ω | f (Y p) ∈ A ∧ p.1 ∈ B})) := by
      apply tendsto_measure_of_eventually_membership
        (fun t => (hA.preimage (hf.comp (hYt t))).inter (hBm.preimage measurable_fst))
        ((hA.preimage (hf.comp hY)).inter (hBm.preimage measurable_fst))
      intro p
      exact (Demon.eventually_countVector_freshRegion n (v p.1) (config p.2)
        (fun F : s => F.1)).mono (fun t ht => by
          change (f (Yt t p) ∈ A ∧ p.1 ∈ B) ↔ (f (Y p) ∈ A ∧ p.1 ∈ B)
          rw [show f (Yt t p) = f (Y p) from ht])
    exact tendsto_nhds_unique hleft (hright.congr (fun t =>
      (hfinite t (f ⁻¹' A) (hA.preimage hf)).symm))
  have heq := congrArg (fun m : Measure (Configuration d) => m C) hmaps
  rw [Measure.map_apply hX hC, Measure.map_apply hY hC,
    Measure.restrict_apply (hC.preimage hX), Measure.restrict_apply (hC.preimage hY)] at heq
  simpa only [X, Y, Demon.exteriorConfiguration, hh, Set.preimage, Set.inter_def,
    Set.mem_ofPred_eq] using heq

set_option maxHeartbeats 800000 in
theorem UnitPoissonCountLaw.demon_open_exterior_joint_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    (ν.prod μ).map (fun p : E × Ω =>
      (Demon.observation config π start n p,
        Demon.exteriorConfiguration n (Demon.observation config π start n p).2 (config p.2))) =
    ((ν.prod μ).prod μ).map (fun p : (E × Ω) × Ω =>
      (Demon.observation config π start n p.1,
        Demon.exteriorConfiguration n (Demon.observation config π start n p.1).2 (config p.2))) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  have hl : Measurable (fun p : E × Ω =>
      (o p, Demon.exteriorConfiguration n (o p).2 (config p.2))) :=
    ho.prodMk ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp ho).prodMk (hc.comp measurable_snd)))
  have hr : Measurable (fun p : (E × Ω) × Ω =>
      (o p.1, Demon.exteriorConfiguration n (o p.1).2 (config p.2))) :=
    (ho.comp measurable_fst).prodMk ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp (ho.comp measurable_fst)).prodMk (hc.comp measurable_snd)))
  apply Measure.ext_prod
  intro P C hP hC
  rw [Measure.map_apply hl (hP.prod hC), Measure.map_apply hr (hP.prod hC)]
  have hB : MeasurableSet[Demon.processInformation config π start n] (o ⁻¹' P) :=
    hP.preimage (comap_measurable _)
  have h := hProcess.demon_open_exterior_inter_event hc hd ν π hD start n C hC hB
  have hh (p : E × Ω) :
      Demon.history (o p).2 n = Demon.swept (config p.2).1 π p.1 start n :=
    Demon.history_observed n _
  simpa only [Set.preimage, mem_prod, Demon.exteriorConfiguration, hh,
    Set.inter_def, mem_inter_iff, Set.mem_ofPred_eq, and_comm] using h

end Capacity
