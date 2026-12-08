import Capacity.DemonUnexplored
import Capacity.ConfigurationLawLimits

/-! Measurable exhaustion of the open exterior of a full demon history.
Increasing finite catalogues of basis windows give eventual equality of every
bounded-window count, preparing the full conditional exterior law. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical Topology

namespace Capacity
namespace Demon

def freshChoice {d : ℕ} (t : FreshWindowIndex d) (n : ℕ)
    (r : Record d) : FreshWindowIndex d :=
  t.filter (fun i => Disjoint (freshBasisWindow i).1 (history r n))

theorem measurable_freshChoice {d : ℕ} (t : FreshWindowIndex d) (n : ℕ) :
    Measurable (freshChoice t n) := by
  apply measurable_finset_iff.mpr
  intro i
  apply measurableSet_setOfPred.mp
  simpa only [freshChoice, Finset.mem_filter, Set.inter_def, Set.mem_ofPred_eq] using
    (MeasurableSet.const (i ∈ t)).inter
      (measurableSet_disjoint_history (freshBasisWindow i).2.1 n)

def freshRegion {d : ℕ} (t : FreshWindowIndex d) (n : ℕ)
    (r : Record d) : PoissonWindow d := freshCandidateWindow (freshChoice t n r)

theorem freshRegion_isOpen {d : ℕ} (t : FreshWindowIndex d) (n : ℕ) (r : Record d) :
    IsOpen (freshRegion t n r).1 := freshCandidateWindow_isOpen _

theorem freshRegion_disjoint {d : ℕ} (t : FreshWindowIndex d) (n : ℕ) (r : Record d) :
    Disjoint (freshRegion t n r).1 (history r n) := by
  apply disjoint_iUnion_left.mpr
  intro i
  apply disjoint_iUnion_left.mpr
  intro hi
  exact (Finset.mem_filter.mp hi).2

theorem freshRegion_mono {d : ℕ} (n : ℕ) (r : Record d) :
    Monotone (fun t : FreshWindowIndex d => (freshRegion t n r).1) := by
  intro s t hst z hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr
    ⟨hst (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩, hzi⟩

theorem freshRegion_subset_exterior {d : ℕ} (t : FreshWindowIndex d)
    (n : ℕ) (r : Record d) :
    (freshRegion t n r).1 ⊆ (closure (history r n))ᶜ := by
  intro z hz hclosure
  exact Set.disjoint_left.mp ((freshRegion_disjoint t n r).closure_right
    (freshRegion_isOpen t n r)) hz hclosure

theorem iUnion_freshRegion {d : ℕ} (n : ℕ) (r : Record d) :
    (⋃ t : FreshWindowIndex d, (freshRegion t n r).1) = (closure (history r n))ᶜ := by
  apply Subset.antisymm
  · exact iUnion_subset (fun t => freshRegion_subset_exterior t n r)
  · intro z hz
    obtain ⟨i, hzi, hi⟩ := exists_freshBasisWindow_subset isClosed_closure.isOpen_compl hz
    have hdisj : Disjoint (freshBasisWindow i).1 (history r n) :=
      Set.disjoint_left.mpr (fun y hy hyh => hi hy (subset_closure hyh))
    exact mem_iUnion.mpr ⟨{i}, mem_iUnion₂.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self i, hdisj⟩, hzi⟩⟩

theorem eventually_mem_freshRegion {d : ℕ} (n : ℕ) (r : Record d)
    {z : Space d} (hz : z ∈ (closure (history r n))ᶜ) :
    ∀ᶠ t : FreshWindowIndex d in atTop, z ∈ (freshRegion t n r).1 := by
  rw [← iUnion_freshRegion n r] at hz
  obtain ⟨s, hs⟩ := mem_iUnion.mp hz
  exact (eventually_ge_atTop s).mono (fun t hst => freshRegion_mono n r hst hs)

theorem eventually_count_freshRegion {d : ℕ} (n : ℕ) (r : Record d)
    (q : Configuration d) (F : PoissonWindow d) :
    ∀ᶠ t : FreshWindowIndex d in atTop,
      configurationCount F (restrictConfiguration (freshRegion t n r).1 q) =
        configurationCount F (restrictConfiguration (closure (history r n))ᶜ q) := by
  have hf : ((q.1 ∩ (closure (history r n))ᶜ) ∩ F.1).Finite :=
    configuration_window_finite (restrictConfiguration (closure (history r n))ᶜ q) F
  have hevent := eventually_subset_of_finite hf (fun z hz =>
    eventually_mem_freshRegion n r hz.1.2)
  filter_upwards [hevent] with t ht
  unfold configurationCount restrictConfiguration
  congr 1
  apply Subset.antisymm
  · rintro z ⟨⟨hzq, hzt⟩, hzF⟩
    exact ⟨⟨hzq, freshRegion_subset_exterior t n r hzt⟩, hzF⟩
  · rintro z hz
    exact ⟨⟨hz.1.1, ht hz⟩, hz.2⟩

def exteriorConfiguration {d : ℕ} (n : ℕ) (r : Record d) (q : Configuration d) :
    Configuration d := restrictConfiguration (closure (history r n))ᶜ q

theorem measurable_exteriorConfiguration {d : ℕ} (n : ℕ) :
    Measurable (fun p : Record d × Configuration d => exteriorConfiguration n p.1 p.2) := by
  apply (measurable_configuration_iff _).mpr
  intro F
  have hm (t : FreshWindowIndex d) : Measurable (fun p : Record d × Configuration d =>
      configurationCount F (restrictConfiguration (freshRegion t n p.1).1 p.2)) :=
    (measurable_configurationCount F).comp (measurable_selected_restriction freshCandidateWindow
      ((measurable_freshChoice t n).comp measurable_fst) measurable_snd)
  apply measurable_of_tendsto_metrizable' (atTop : Filter (FreshWindowIndex d)) hm
  apply tendsto_pi_nhds.mpr
  intro p
  exact tendsto_const_nhds.congr'
    ((eventually_count_freshRegion n p.1 p.2 F).mono (fun t ht => ht.symm))

theorem eventually_countVector_freshRegion {d : ℕ} {ι : Type*} [Fintype ι]
    (n : ℕ) (r : Record d) (q : Configuration d) (F : ι → PoissonWindow d) :
    ∀ᶠ t : FreshWindowIndex d in atTop,
      (fun i => configurationCount (F i) (restrictConfiguration (freshRegion t n r).1 q)) =
        (fun i => configurationCount (F i) (exteriorConfiguration n r q)) := by
  have h : ∀ᶠ t : FreshWindowIndex d in atTop, ∀ i,
      configurationCount (F i) (restrictConfiguration (freshRegion t n r).1 q) =
        configurationCount (F i) (exteriorConfiguration n r q) :=
    eventually_all.mpr (fun i => eventually_count_freshRegion n r q (F i))
  exact h.mono (fun t ht => funext ht)

end Demon
end Capacity
