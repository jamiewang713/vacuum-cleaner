import Capacity.PrefixFreshExhaustion

/-! Replacing the configuration in a prefix-selected untouched window by an
independent copy preserves its joint law with the observed prefix. Selection is
from a countable catalogue; overlapping candidate windows cause no extra factor. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem measurable_selected_restriction {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (F : ι → PoissonWindow d) {χ : Ω → ι} (hχ : Measurable χ)
    {config : Ω → Configuration d} (hc : Measurable config) :
    Measurable (fun ω => restrictConfiguration (F (χ ω)).1 (config ω)) := by
  have hm : Measurable (fun p : ι × Configuration d => restrictConfiguration (F p.1).1 p.2) :=
    measurable_from_prod_countable_right (fun i => measurable_restrictConfiguration (F i).1 (F i).2.1)
  exact hm.comp (hχ.prodMk hc)

theorem UnitPoissonCountLaw.selected_region_inter_event_of_measurable
    {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (F : ι → PoissonWindow d) (hF : ∀ i, IsOpen (F i).1)
    (start : Space d) (n : ℕ) (χ : Ω → ι)
    (hχ : Measurable[greedyPrefixInformation config start n] χ)
    (hdisj : ∀ ω, Disjoint (F (χ ω)).1 (sweptHistory (config ω).1 start n))
    (C : Set (Configuration d)) (hC : MeasurableSet C)
    {B : Set Ω} (hB : MeasurableSet[greedyPrefixInformation config start n] B) :
    μ ({ω | restrictConfiguration (F (χ ω)).1 (config ω) ∈ C} ∩ B) =
      (μ.prod μ) {p : Ω × Ω |
        restrictConfiguration (F (χ p.1)).1 (config p.2) ∈ C ∧ p.1 ∈ B} := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hle : greedyPrefixInformation config start n ≤ ‹MeasurableSpace Ω› :=
    ((measurable_greedyPrefix start n).comp hc).comap_le
  let D : ι → Set Ω := fun i => B ∩ {ω | χ ω = i}
  let A : ι → Set Ω := fun i => {ω | restrictConfiguration (F i).1 (config ω) ∈ C}
  have hDpast (i : ι) : MeasurableSet[greedyPrefixInformation config start n] (D i) :=
    hB.inter (hχ (measurableSet_singleton i))
  have hD (i : ι) : MeasurableSet (D i) := hle _ (hDpast i)
  have hA (i : ι) : MeasurableSet (A i) :=
    hC.preimage ((measurable_restrictConfiguration (F i).1 (F i).2.1).comp hc)
  have hguard (i : ι) : {ω | Disjoint (F i).1 (sweptHistory (config ω).1 start n)} ∩ D i = D i := by
    apply inter_eq_right.mpr
    intro ω hω
    have hi : χ ω = i := hω.2
    change Disjoint (F i).1 (sweptHistory (config ω).1 start n)
    rw [← hi]
    exact hdisj ω
  have hstep (i : ι) : μ (A i ∩ D i) = (μ.prod μ) (D i ×ˢ A i) := by
    have h := hProcess.inside_inter_untouched_event hd (F i) (hF i) start n C hC (hDpast i)
    rw [hguard] at h
    exact h.trans (by rw [Measure.prod_prod, mul_comm])
  have hdj : Pairwise (fun i j : ι => Disjoint (D i) (D j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun ω hi hj => hij (hi.2.symm.trans hj.2))
  have hleft : {ω | restrictConfiguration (F (χ ω)).1 (config ω) ∈ C} ∩ B =
      ⋃ i, A i ∩ D i := by
    ext ω
    simp only [A, D, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨h, hBω⟩; exact ⟨χ ω, h, hBω, rfl⟩
    · rintro ⟨i, h, hBω, hi⟩; exact ⟨by simpa only [hi] using h, hBω⟩
  have hright : {p : Ω × Ω | restrictConfiguration (F (χ p.1)).1 (config p.2) ∈ C ∧ p.1 ∈ B} =
      ⋃ i, D i ×ˢ A i := by
    ext p
    simp only [A, D, mem_iUnion, mem_prod, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h, hBp⟩; exact ⟨χ p.1, ⟨hBp, rfl⟩, h⟩
    · rintro ⟨i, ⟨hBp, hi⟩, h⟩; exact ⟨by simpa only [hi] using h, hBp⟩
  rw [hleft, hright, measure_iUnion
    (fun i j hij => (hdj hij).mono inter_subset_right inter_subset_right)
    (fun i => (hA i).inter (hD i)), measure_iUnion]
  · exact tsum_congr hstep
  · intro i j hij
    exact Set.disjoint_left.mpr (fun p hi hj => Set.disjoint_left.mp (hdj hij) hi.1 hj.1)
  · exact fun i => (hD i).prod (hA i)

/-- The product uses the completed original spaces, whose measurable configuration
maps are already consequences of the count laws. Thus there is no new model premise. -/
theorem UnitPoissonCountLaw.selected_region_inter_event
    {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (F : ι → PoissonWindow d) (hF : ∀ i, IsOpen (F i).1)
    (start : Space d) (n : ℕ) (χ : Ω → ι)
    (hχ : Measurable[greedyPrefixInformation config start n] χ)
    (hdisj : ∀ ω, Disjoint (F (χ ω)).1 (sweptHistory (config ω).1 start n))
    (C : Set (Configuration d)) (hC : MeasurableSet C)
    {B : Set Ω} (hB : MeasurableSet[greedyPrefixInformation config start n] B) :
    μ ({ω | restrictConfiguration (F (χ ω)).1 (config ω) ∈ C} ∩ B) =
      (μ.completion.prod μ.completion) {p : NullMeasurableSpace Ω μ × NullMeasurableSpace Ω μ |
        restrictConfiguration (F (χ p.1)).1 (config p.2) ∈ C ∧ p.1 ∈ B} :=
  hProcess.completion.selected_region_inter_event_of_measurable
    hProcess.configuration_measurable_completion hd F hF start n χ hχ hdisj C hC hB

theorem UnitPoissonCountLaw.prefixFreshRegion_inter_event
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (t : FreshWindowIndex d) (start : Space d) (n : ℕ)
    (C : Set (Configuration d)) (hC : MeasurableSet C)
    {B : Set Ω} (hB : MeasurableSet[greedyPrefixInformation config start n] B) :
    μ ({ω | restrictConfiguration (prefixFreshRegion t n (greedyPrefix start n (config ω))).1
        (config ω) ∈ C} ∩ B) =
      (μ.completion.prod μ.completion) {p : NullMeasurableSpace Ω μ × NullMeasurableSpace Ω μ |
        restrictConfiguration (prefixFreshRegion t n (greedyPrefix start n (config p.1))).1
          (config p.2) ∈ C ∧ p.1 ∈ B} :=
  hProcess.selected_region_inter_event hd freshCandidateWindow freshCandidateWindow_isOpen
    start n (fun ω => prefixFreshChoice t n (greedyPrefix start n (config ω)))
    (measurable_prefixFreshChoice_information config start n t)
    (fun ω => prefixFreshRegion_greedy_disjoint t start n (config ω)) C hC hB

end Capacity
