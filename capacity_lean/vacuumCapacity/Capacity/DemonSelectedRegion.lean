import Capacity.DemonFreshExhaustion
import Capacity.DemonRandomization

/-! Replacing dust in a history-selected untouched window by an independent
Poisson copy, with the demon's external seed included in the conditioning. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity
namespace Demon

variable {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {D : Set (Space d)}

def observation (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (n : ℕ) (p : E × Ω) : E × Record d :=
  (p.1, observedRecord π p.1 start n (config p.2))

theorem measurable_observation {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    Measurable (observation config π start n) :=
  measurable_fst.prodMk ((measurable_observed n).comp
    ((measurable_record π hD start n).comp
      ((hc.comp measurable_snd).prodMk measurable_fst)))

abbrev processInformation (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (n : ℕ) : MeasurableSpace (E × Ω) :=
  MeasurableSpace.comap (observation config π start n) inferInstance

end Demon

theorem UnitPoissonCountLaw.demon_inside_inter_untouched_event
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (F : PoissonWindow d) (hF : IsOpen F.1) (start : Space d) (n : ℕ)
    (C : Set (Configuration d)) (hC : MeasurableSet C)
    {B : Set (E × Ω)} (hB : MeasurableSet[Demon.processInformation config π start n] B) :
    (ν.prod μ) ({p : E × Ω | restrictConfiguration F.1 (config p.2) ∈ C} ∩
      ({p : E × Ω | Disjoint F.1 (Demon.swept (config p.2).1 π p.1 start n)} ∩ B)) =
    μ {ω | restrictConfiguration F.1 (config ω) ∈ C} *
      (ν.prod μ) ({p : E × Ω |
        Disjoint F.1 (Demon.swept (config p.2).1 π p.1 start n)} ∩ B) := by
  obtain ⟨P, hP, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  exact hProcess.demon_randomized_inside_inter_untouched_prefix hc hd ν π hD
    F hF start n C hC hP

theorem UnitPoissonCountLaw.demon_selected_region_inter_event
    {d : ℕ} {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (F : ι → PoissonWindow d) (hF : ∀ i, IsOpen (F i).1)
    (start : Space d) (n : ℕ) (χ : E × Ω → ι)
    (hχ : Measurable[Demon.processInformation config π start n] χ)
    (hdisj : ∀ p : E × Ω, Disjoint (F (χ p)).1 (Demon.swept (config p.2).1 π p.1 start n))
    (C : Set (Configuration d)) (hC : MeasurableSet C)
    {B : Set (E × Ω)} (hB : MeasurableSet[Demon.processInformation config π start n] B) :
    (ν.prod μ) ({p : E × Ω | restrictConfiguration (F (χ p)).1 (config p.2) ∈ C} ∩ B) =
      ((ν.prod μ).prod μ) {p : (E × Ω) × Ω |
        restrictConfiguration (F (χ p.1)).1 (config p.2) ∈ C ∧ p.1 ∈ B} := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let M := ν.prod μ
  have hle : Demon.processInformation config π start n ≤
      (inferInstance : MeasurableSpace (E × Ω)) :=
    (Demon.measurable_observation hc π hD start n).comap_le
  let Q : ι → Set (E × Ω) := fun i => B ∩ {p | χ p = i}
  let A : ι → Set Ω := fun i => {ω | restrictConfiguration (F i).1 (config ω) ∈ C}
  have hQpast (i : ι) : MeasurableSet[Demon.processInformation config π start n] (Q i) :=
    hB.inter (hχ (measurableSet_singleton i))
  have hQ (i : ι) : MeasurableSet (Q i) := hle _ (hQpast i)
  have hA (i : ι) : MeasurableSet (A i) :=
    hC.preimage ((measurable_restrictConfiguration (F i).1 (F i).2.1).comp hc)
  have hguard (i : ι) : {p : E × Ω |
      Disjoint (F i).1 (Demon.swept (config p.2).1 π p.1 start n)} ∩ Q i = Q i := by
    apply inter_eq_right.mpr
    intro p hp
    change Disjoint (F i).1 (Demon.swept (config p.2).1 π p.1 start n)
    rw [← hp.2]
    exact hdisj p
  have hstep (i : ι) : M ((Prod.snd ⁻¹' A i) ∩ Q i) = (M.prod μ) (Q i ×ˢ A i) := by
    have h := hProcess.demon_inside_inter_untouched_event hc hd ν π hD
      (F i) (hF i) start n C hC (hQpast i)
    rw [hguard] at h
    exact h.trans (by rw [Measure.prod_prod, mul_comm])
  have hdj : Pairwise (fun i j : ι => Disjoint (Q i) (Q j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun p hi hj => hij (hi.2.symm.trans hj.2))
  have hleft : {p : E × Ω | restrictConfiguration (F (χ p)).1 (config p.2) ∈ C} ∩ B =
      ⋃ i, (Prod.snd ⁻¹' A i) ∩ Q i := by
    ext p
    simp only [A, Q, mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨χ p, h, hp, rfl⟩
    · rintro ⟨i, h, hp, hi⟩
      exact ⟨by simpa only [hi] using h, hp⟩
  have hright : {p : (E × Ω) × Ω |
      restrictConfiguration (F (χ p.1)).1 (config p.2) ∈ C ∧ p.1 ∈ B} =
      ⋃ i, Q i ×ˢ A i := by
    ext p
    simp only [A, Q, mem_iUnion, mem_prod, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨χ p.1, ⟨hp, rfl⟩, h⟩
    · rintro ⟨i, ⟨hp, hi⟩, h⟩
      exact ⟨by simpa only [hi] using h, hp⟩
  change M _ = (M.prod μ) _
  rw [hleft, hright, measure_iUnion
    (fun i j hij => (hdj hij).mono inter_subset_right inter_subset_right)
    (fun i => ((hA i).preimage measurable_snd).inter (hQ i)), measure_iUnion]
  · exact tsum_congr hstep
  · intro i j hij
    exact Set.disjoint_left.mpr (fun p hi hj => Set.disjoint_left.mp (hdj hij) hi.1 hj.1)
  · exact fun i => (hQ i).prod (hA i)

end Capacity
