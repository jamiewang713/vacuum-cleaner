import Capacity.PoissonRegionIndependence
import Capacity.PoissonNullSets
import Capacity.FreshWindowApproximation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! No radial ties at the fixed starting point or at a Poisson point. This is
derived from the original Poisson count laws by separating one candidate point
from the other two with a member of a countable basis. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem LocallyFiniteConfiguration.countable {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) : S.Countable := by
  apply (countable_iUnion (fun n : ℕ => (hS 0 n).countable)).mono
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : Space d))
  exact mem_iUnion.mpr ⟨n, hx, hn.le⟩

def CrossRadialSeparation {d : ℕ} (start : Space d)
    (q r : Configuration d) : Prop :=
  ∀ x ∈ insert start q.1, ∀ z ∈ q.1, ∀ y ∈ r.1, dist x y ≠ dist x z

private theorem measurableSet_radial_separation {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {q r : Ω → Configuration d} {x : Ω → Space d}
    (hq : Measurable q) (hr : Measurable r) (hx : Measurable x) :
    MeasurableSet {ω | ∀ z ∈ (q ω).1, ∀ y ∈ (r ω).1,
      dist (x ω) y ≠ dist (x ω) z} := by
  apply measurableSet_forall_configuration hq
  apply measurableSet_forall_configuration (hr.comp measurable_fst)
  exact (measurableSet_eq_fun
    ((hx.comp (measurable_fst.comp measurable_fst)).dist measurable_snd)
    ((hx.comp (measurable_fst.comp measurable_fst)).dist
      (measurable_snd.comp measurable_fst))).compl

theorem measurableSet_crossRadialSeparation {d : ℕ} (start : Space d) :
    MeasurableSet {p : Configuration d × Configuration d |
      CrossRadialSeparation start p.1 p.2} := by
  have hstart := measurableSet_radial_separation measurable_fst measurable_snd
    (measurable_const (a := start))
  have hpoints : MeasurableSet {p : Configuration d × Configuration d |
      ∀ x ∈ p.1.1, ∀ z ∈ p.1.1, ∀ y ∈ p.2.1, dist x y ≠ dist x z} := by
    apply measurableSet_forall_configuration measurable_fst
    exact measurableSet_radial_separation (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd
  simpa only [CrossRadialSeparation, forall_mem_insert, Set.inter_def,
    Set.mem_ofPred_eq] using hstart.inter hpoints

theorem UnitPoissonCountLaw.crossRadialSeparation_fixed_ae
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (q : Configuration d) :
    ∀ᵐ ω ∂μ, CrossRadialSeparation start q (config ω) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  change ∀ᵐ ω ∂μ, ∀ x ∈ insert start q.1, ∀ z ∈ q.1,
    ∀ y ∈ (config ω).1, dist x y ≠ dist x z
  apply (ae_ball_iff (q.2.countable.insert start)).mpr
  intro x _
  apply (ae_ball_iff q.2.countable).mpr
  intro z _
  filter_upwards [hProcess.disjoint_null_set_ae isClosed_sphere.measurableSet
    (Measure.addHaar_sphere volume x (dist x z))] with ω hω
  intro y hy heq
  exact Set.disjoint_left.mp hω hy (by
    change dist y x = dist x z
    rwa [dist_comm y x])

/-- Independence transfers the independent-copy null event to the two restrictions
of the same process. No exploration or no-ties hypothesis is used. -/
theorem UnitPoissonCountLaw.crossRadialSeparation_restrictions_ae_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) {A : Set (Space d)} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, CrossRadialSeparation start
      (restrictConfiguration Aᶜ (config ω)) (restrictConfiguration A (config ω)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let f := fun ω => restrictConfiguration Aᶜ (config ω)
  let g := fun ω => restrictConfiguration A (config ω)
  have hf : Measurable f := (measurable_restrictConfiguration Aᶜ hA.compl).comp hc
  have hg : Measurable g := (measurable_restrictConfiguration A hA).comp hc
  have hp := measurableSet_crossRadialSeparation start
  have hpair : Measurable (fun p : Ω × Ω => (f p.1, g p.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  have hae : ∀ᵐ p : Ω × Ω ∂μ.prod μ, CrossRadialSeparation start (f p.1) (g p.2) := by
    apply (Measure.ae_prod_iff_ae_ae (hp.preimage hpair)).mpr
    apply Filter.Eventually.of_forall
    intro ω
    filter_upwards [hProcess.crossRadialSeparation_fixed_ae hd start (f ω)] with η hη
    intro x hx z hz y hy
    exact hη x hx z hz y hy.1
  have hlaw : μ.map (fun ω => (f ω, g ω)) =
      (μ.prod μ).map (fun p : Ω × Ω => (f p.1, g p.2)) := by
    exact ((hProcess.restricted_configurations_independent hA.compl hA
      disjoint_compl_left).map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).trans
        (Measure.map_prod_map μ μ hf hg)
  apply (ae_map_iff (hf.prodMk hg).aemeasurable hp).mp
  rw [hlaw]
  exact (ae_map_iff hpair.aemeasurable hp).mpr hae

theorem UnitPoissonCountLaw.crossRadialSeparation_restrictions_ae
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) {A : Set (Space d)} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, CrossRadialSeparation start
      (restrictConfiguration Aᶜ (config ω)) (restrictConfiguration A (config ω)) :=
  hProcess.completion.crossRadialSeparation_restrictions_ae_of_measurable
    hProcess.configuration_measurable_completion hd start hA

/-- Almost surely every radius about the start or a configuration point contains
at most one configuration point. The conclusion holds simultaneously at all centers. -/
theorem UnitPoissonCountLaw.radial_injective_ae
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d) :
    ∀ᵐ ω ∂μ, ∀ x ∈ insert start (config ω).1,
      Set.InjOn (dist x) (config ω).1 := by
  have hsep : ∀ i : FreshBasisIndex d, ∀ᵐ ω ∂μ,
      CrossRadialSeparation start
        (restrictConfiguration (freshBasisWindow i).1ᶜ (config ω))
        (restrictConfiguration (freshBasisWindow i).1 (config ω)) :=
    fun i => hProcess.crossRadialSeparation_restrictions_ae hd start (freshBasisWindow i).2.1
  filter_upwards [ae_all_iff.mpr hsep] with ω hω
  intro x hx y hy z hz heq
  by_contra hyz
  have hyx : y ≠ x := by
    intro h
    subst y
    have hxz : x = z := dist_eq_zero.mp (by simpa using heq.symm)
    exact hyz hxz
  obtain ⟨i, hyi, hi⟩ := exists_freshBasisWindow_subset
    (isClosed_singleton.union isClosed_singleton).isOpen_compl
    (show y ∈ ({x} ∪ {z})ᶜ by simp only [mem_compl_iff, mem_union, mem_singleton_iff]; tauto)
  have hxi : x ∉ (freshBasisWindow i).1 := fun h => (hi h) (Or.inl rfl)
  have hzi : z ∉ (freshBasisWindow i).1 := fun h => (hi h) (Or.inr rfl)
  have hcenter : x ∈ insert start (restrictConfiguration (freshBasisWindow i).1ᶜ (config ω)).1 := by
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hxi⟩
  exact hω i x hcenter z ⟨hz, hzi⟩ y ⟨hy, hyi⟩ heq

end Capacity
