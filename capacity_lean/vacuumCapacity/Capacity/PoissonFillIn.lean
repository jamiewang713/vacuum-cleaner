import Capacity.OpenExteriorPoissonLaw
import Capacity.ExplorationBoundary
import Capacity.GreedyContinuation

/-! Filling the closed explored region with an independent Poisson process.
The construction keeps the actual exterior and has the original full Poisson
law, independently of the revealed prefix. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

def spliceConfiguration {d : ℕ} (A : Set (Space d)) (q r : Configuration d) :
    Configuration d :=
  ⟨(q.1 ∩ Aᶜ) ∪ (r.1 ∩ A), fun z s =>
    ((q.2 z s).union (r.2 z s)).subset (fun _ h => by
      rcases h.1 with hq | hr
      · exact Or.inl ⟨hq.1, h.2⟩
      · exact Or.inr ⟨hr.1, h.2⟩)⟩

theorem configurationCount_splice {d : ℕ} (A : Set (Space d))
    (q r : Configuration d) (E : PoissonWindow d) :
    configurationCount E (spliceConfiguration A q r) =
      configurationCount E (restrictConfiguration Aᶜ q) +
        configurationCount E (restrictConfiguration A r) := by
  change (((q.1 ∩ Aᶜ) ∪ (r.1 ∩ A)) ∩ E.1).ncard = _
  rw [Set.union_inter_distrib_right]
  exact Set.ncard_union_eq
    (disjoint_compl_left.mono (fun _ h => h.1.2) (fun _ h => h.1.2))
    (configuration_window_finite (restrictConfiguration Aᶜ q) E)
    (configuration_window_finite (restrictConfiguration A r) E)

@[simp] theorem spliceConfiguration_self {d : ℕ} (A : Set (Space d))
    (q : Configuration d) : spliceConfiguration A q q = q := by
  apply Subtype.ext
  ext x
  simp only [spliceConfiguration, mem_union, mem_inter_iff, mem_compl_iff]
  tauto

@[simp] theorem spliceConfiguration_restrict {d : ℕ} (A : Set (Space d))
    (q r : Configuration d) :
    spliceConfiguration A (restrictConfiguration Aᶜ q) (restrictConfiguration A r) =
      spliceConfiguration A q r := by
  apply Subtype.ext
  ext x
  simp only [spliceConfiguration, restrictConfiguration, mem_union, mem_inter_iff]
  tauto

@[simp] theorem spliceConfiguration_restrict_left {d : ℕ} (A : Set (Space d))
    (q r : Configuration d) :
    spliceConfiguration A (restrictConfiguration Aᶜ q) r = spliceConfiguration A q r := by
  apply Subtype.ext
  ext x
  simp only [spliceConfiguration, restrictConfiguration, mem_union, mem_inter_iff]
  tauto

theorem configurationCount_restrict_complement {d : ℕ} (A : Set (Space d))
    (q : Configuration d) (E : PoissonWindow d) :
    configurationCount E (restrictConfiguration A q) = configurationCount E q -
      configurationCount E (restrictConfiguration Aᶜ q) := by
  have h := configurationCount_splice A q q E
  rw [spliceConfiguration_self] at h
  omega

theorem measurable_spliceConfiguration {d : ℕ} {A : Set (Space d)}
    (hA : MeasurableSet A) :
    Measurable (fun p : Configuration d × Configuration d => spliceConfiguration A p.1 p.2) := by
  apply (measurable_configuration_iff _).mpr
  intro E
  simp only [configurationCount_splice]
  exact ((measurable_configurationCount E).comp
    ((measurable_restrictConfiguration Aᶜ hA.compl).comp measurable_fst)).add
      ((measurable_configurationCount E).comp
        ((measurable_restrictConfiguration A hA).comp measurable_snd))

theorem measurable_pathSpliceConfiguration {d : ℕ} (n : ℕ) :
    Measurable (fun p : Path d × (Configuration d × Configuration d) =>
      spliceConfiguration (closure (pathHistory p.1 n)) p.2.1 p.2.2) := by
  apply (measurable_configuration_iff _).mpr
  intro E
  simp only [configurationCount_splice]
  simp_rw [configurationCount_restrict_complement (closure (pathHistory _ n))]
  have hleft : Measurable (fun p : Path d × (Configuration d × Configuration d) =>
      configurationCount E (pathExteriorConfiguration n p.1 p.2.1)) :=
    (measurable_configurationCount E).comp ((measurable_pathExteriorConfiguration n).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hright : Measurable (fun p : Path d × (Configuration d × Configuration d) =>
      configurationCount E (pathExteriorConfiguration n p.1 p.2.2)) :=
    (measurable_configurationCount E).comp ((measurable_pathExteriorConfiguration n).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  exact hleft.add (((measurable_configurationCount E).comp
    (measurable_snd.comp measurable_snd)).sub hright)

/-- Splicing two independent copies across any deterministic measurable region
reconstructs the original configuration law. -/
theorem UnitPoissonCountLaw.splice_configuration_law_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {A : Set (Space d)} (hA : MeasurableSet A) :
    (μ.prod μ).map (fun p : Ω × Ω => spliceConfiguration A (config p.1) (config p.2)) =
      μ.map config := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let f := fun ω => restrictConfiguration Aᶜ (config ω)
  let g := fun ω => restrictConfiguration A (config ω)
  have hf : Measurable f := (measurable_restrictConfiguration Aᶜ hA.compl).comp hc
  have hg : Measurable g := (measurable_restrictConfiguration A hA).comp hc
  have hpair : μ.map (fun ω => (f ω, g ω)) =
      (μ.prod μ).map (fun p : Ω × Ω => (f p.1, g p.2)) :=
    ((hProcess.restricted_configurations_independent hA.compl hA
      disjoint_compl_left).map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).trans
        (Measure.map_prod_map μ μ hf hg)
  have h := congrArg (fun ν : Measure (Configuration d × Configuration d) =>
    ν.map (fun p => spliceConfiguration A p.1 p.2)) hpair
  have hm : Measurable (fun p : Ω × Ω => (f p.1, g p.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  rw [Measure.map_map (measurable_spliceConfiguration hA) (hf.prodMk hg),
    Measure.map_map (measurable_spliceConfiguration hA) hm] at h
  simpa only [Function.comp_def, f, g, spliceConfiguration_restrict,
    spliceConfiguration_self] using h.symm

set_option maxHeartbeats 800000 in
/-- Conditional fill-in law: the filled full configuration is independent of the
entire revealed prefix and has exactly the original configuration law. -/
theorem UnitPoissonCountLaw.fill_in_joint_law_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    (μ.prod μ).map (fun p : Ω × Ω => (greedyPrefix start n (config p.1),
      spliceConfiguration (closure (sweptHistory (config p.1).1 start n))
        (config p.1) (config p.2))) =
      (μ.map (fun ω => greedyPrefix start n (config ω))).prod (μ.map config) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let v := fun ω => greedyPrefix start n (config ω)
  have hv : Measurable v := (measurable_greedyPrefix start n).comp hc
  have hh (ω : Ω) : pathHistory (v ω) n = sweptHistory (config ω).1 start n :=
    (pathHistory_frozen (greedyPath (config ω).1 start) n).trans
      (pathHistory_greedyPath (config ω).1 start n)
  let X := fun ω => (v ω, pathExteriorConfiguration n (v ω) (config ω))
  let Y := fun p : Ω × Ω => (v p.1, pathExteriorConfiguration n (v p.1) (config p.2))
  have hX : Measurable X := hv.prodMk
    ((measurable_pathExteriorConfiguration n).comp (hv.prodMk hc))
  have hY : Measurable Y := (hv.comp measurable_fst).prodMk
    ((measurable_pathExteriorConfiguration n).comp
      ((hv.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  have hlaw : μ.map X = (μ.prod μ).map Y :=
    hProcess.open_exterior_joint_law_of_measurable hc hd start n
  let filled := fun p : Ω × Ω =>
    spliceConfiguration (closure (pathHistory (v p.1) n)) (config p.1) (config p.2)
  have hf : Measurable filled := (measurable_pathSpliceConfiguration n).comp
    ((hv.comp measurable_fst).prodMk
      ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  have hpair : Measurable (fun p : Ω × Ω => (v p.1, filled p)) :=
    (hv.comp measurable_fst).prodMk hf
  change (μ.prod μ).map (fun p : Ω × Ω => (v p.1,
    spliceConfiguration (closure (sweptHistory (config p.1).1 start n))
      (config p.1) (config p.2))) = (μ.map v).prod (μ.map config)
  simp_rw [← hh]
  change (μ.prod μ).map (fun p : Ω × Ω => (v p.1, filled p)) =
    (μ.map v).prod (μ.map config)
  apply Measure.ext_prod
  intro P C hP hC
  rw [Measure.map_apply hpair (hP.prod hC), Measure.prod_prod,
    Measure.map_apply hv hP, Measure.map_apply hc hC]
  let G := fun q : Path d × Configuration d =>
    μ {η | q.1 ∈ P ∧ spliceConfiguration (closure (pathHistory q.1 n)) q.2 (config η) ∈ C}
  have htest : MeasurableSet {p : (Path d × Configuration d) × Ω |
      p.1.1 ∈ P ∧ spliceConfiguration (closure (pathHistory p.1.1 n)) p.1.2 (config p.2) ∈ C} :=
    (hP.preimage (measurable_fst.comp measurable_fst)).inter
      (hC.preimage ((measurable_pathSpliceConfiguration n).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (hc.comp measurable_snd)))))
  have hG : Measurable G := measurable_measure_prodMk_left htest
  have hinner (ω : Ω) : (∫⁻ η, G (Y (ω, η)) ∂μ) =
      P.indicator (fun _ => μ (config ⁻¹' C)) (v ω) := by
    by_cases hp : v ω ∈ P
    · simp only [G, Y, pathExteriorConfiguration, spliceConfiguration_restrict_left,
        hp, true_and, Set.indicator_of_mem hp]
      have hsp : Measurable (fun p : Ω × Ω =>
          spliceConfiguration (closure (pathHistory (v ω) n)) (config p.1) (config p.2)) :=
        (measurable_spliceConfiguration isClosed_closure.measurableSet).comp
          ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd))
      have ht := hC.preimage hsp
      have hcpl := congrArg (fun ν : Measure (Configuration d) => ν C)
        (hProcess.splice_configuration_law_of_measurable hc
          (A := closure (pathHistory (v ω) n)) isClosed_closure.measurableSet)
      rw [Measure.map_apply hsp hC,
        Measure.map_apply hc hC, Measure.prod_apply ht] at hcpl
      exact hcpl
    · simp [G, Y, hp]
  calc
    _ = ∫⁻ ω, G (X ω) ∂μ := by
      rw [Measure.prod_apply ((hP.prod hC).preimage hpair)]
      apply lintegral_congr
      intro ω
      simp only [G, X, pathExteriorConfiguration, spliceConfiguration_restrict_left]
      rfl
    _ = ∫⁻ q, G q ∂μ.map X := (lintegral_map hG hX).symm
    _ = ∫⁻ q, G q ∂(μ.prod μ).map Y := by rw [hlaw]
    _ = ∫⁻ p, G (Y p) ∂μ.prod μ := lintegral_map hG hY
    _ = ∫⁻ ω, ∫⁻ η, G (Y (ω, η)) ∂μ ∂μ :=
      lintegral_prod _ (hG.comp hY).aemeasurable
    _ = ∫⁻ ω, P.indicator (fun _ => μ (config ⁻¹' C)) (v ω) ∂μ :=
      lintegral_congr hinner
    _ = _ := by rw [lintegral_indicator_const_comp hv hP, mul_comm]

theorem UnitPoissonCountLaw.fill_in_joint_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    (μ.completion.prod μ.completion).map
      (fun p : NullMeasurableSpace Ω μ × NullMeasurableSpace Ω μ =>
        (greedyPrefix start n (config p.1),
          spliceConfiguration (closure (sweptHistory (config p.1).1 start n))
            (config p.1) (config p.2))) =
      (μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
        greedyPrefix start n (config ω))).prod
          (μ.completion.map (fun ω : NullMeasurableSpace Ω μ => config ω)) :=
  hProcess.completion.fill_in_joint_law_of_measurable
    hProcess.configuration_measurable_completion hd start n

/-- Almost surely, the cleaner in the filled configuration is exactly the actual
continuation for every finite interval on which it avoids the closed old history.
This holds for every fill configuration, not merely almost every independent copy. -/
theorem UnitPoissonCountLaw.fill_in_continuation_ae
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d) :
    ∀ᵐ ω ∂μ, ∀ (copy : Configuration d) (n H : ℕ),
      (∀ k : ℕ, 1 ≤ k → k ≤ H →
        greedyPath (spliceConfiguration (closure (sweptHistory (config ω).1 start n))
          (config ω) copy).1 (greedyPath (config ω).1 start n) k ∉
            closure (sweptHistory (config ω).1 start n)) →
      ∀ k ≤ H, greedyPath (config ω).1 start (n + k) =
        greedyPath (spliceConfiguration (closure (sweptHistory (config ω).1 start n))
          (config ω) copy).1 (greedyPath (config ω).1 start n) k := by
  filter_upwards [hProcess.ae_infinite hd, hProcess.fresh_closed_configuration_eq_ae hd start]
    with ω hi heq
  intro copy n H havoid
  let S := (config ω).1
  let K := closure (sweptHistory S start n)
  let filled := spliceConfiguration K (config ω) copy
  have hagree : filled.1 \ K = S \ K := by
    ext y
    simp only [filled, spliceConfiguration, mem_sdiff, mem_union, mem_inter_iff,
      mem_compl_iff, S]
    tauto
  have hinf : (S \ K).Infinite := by
    rw [heq n, fresh_configuration_eq (config ω).2 hi]
    exact hi.sdiff (walkState S start n).2.finite_toSet
  have hfilled : filled.1.Infinite := (hagree.symm ▸ hinf).mono sdiff_subset
  intro k hk
  calc
    _ = greedyPath (S \ sweptHistory S start n) (greedyPath S start n) k :=
      (greedyPath_restart_outside_history (config ω).2 hi start n k).symm
    _ = greedyPath (S \ K) (greedyPath S start n) k := by rw [heq n]
    _ = greedyPath (filled.1 \ K) (greedyPath S start n) k := by rw [hagree]
    _ = _ := greedyPath_erase_prefix_of_avoids filled.2 hfilled _ H havoid k hk

end Capacity
