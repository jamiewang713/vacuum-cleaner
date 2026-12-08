import Capacity.UnexploredPoissonLaw
import Capacity.PathHistory

/-! A prefix-measurable exhaustion of the open exterior of the swept history.
At each finite catalogue we retain every basis window disjoint from the history.
The catalogues increase over finite subsets of a fixed countable basis. Local
finiteness makes every bounded-window count eventually equal to its limit. -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Classical Topology

namespace Capacity

theorem measurableSet_disjoint_pathHistory {d : ℕ} {F : Set (Space d)}
    (hF : MeasurableSet F) (n : ℕ) :
    MeasurableSet {v : Path d | Disjoint F (pathHistory v n)} := by
  induction n with
  | zero =>
      simpa [pathHistory, disjoint_singleton_right, Set.preimage, Set.compl_def] using
        (hF.preimage (measurable_pi_apply 0)).compl
  | succ n ih =>
      simpa [pathHistory, disjoint_union_right, disjoint_singleton_right,
        Set.preimage, Set.compl_def, Set.inter_def, and_comm, and_left_comm, and_assoc] using
        ih.inter (((hF.preimage (measurable_pi_apply (n + 1))).compl).inter
          (((hF.preimage (measurable_pi_apply n)).compl).inter
            (measurableSet_disjoint_moving_step_ball F
              (measurable_pi_apply n) (measurable_pi_apply (n + 1)))))

def prefixFreshChoice {d : ℕ} (t : FreshWindowIndex d) (n : ℕ)
    (v : Path d) : FreshWindowIndex d :=
  t.filter (fun i => Disjoint (freshBasisWindow i).1 (pathHistory v n))

theorem measurable_prefixFreshChoice {d : ℕ} (t : FreshWindowIndex d) (n : ℕ) :
    Measurable (prefixFreshChoice t n) := by
  apply measurable_finset_iff.mpr
  intro i
  apply measurableSet_setOfPred.mp
  simpa only [prefixFreshChoice, Finset.mem_filter, Set.inter_def, Set.mem_ofPred_eq] using
    (MeasurableSet.const (i ∈ t)).inter
      (measurableSet_disjoint_pathHistory (freshBasisWindow i).2.1 n)

def prefixFreshRegion {d : ℕ} (t : FreshWindowIndex d) (n : ℕ)
    (v : Path d) : PoissonWindow d := freshCandidateWindow (prefixFreshChoice t n v)

theorem prefixFreshRegion_isOpen {d : ℕ} (t : FreshWindowIndex d) (n : ℕ) (v : Path d) :
    IsOpen (prefixFreshRegion t n v).1 := freshCandidateWindow_isOpen _

theorem prefixFreshRegion_disjoint {d : ℕ} (t : FreshWindowIndex d) (n : ℕ) (v : Path d) :
    Disjoint (prefixFreshRegion t n v).1 (pathHistory v n) := by
  apply disjoint_iUnion_left.mpr
  intro i
  apply disjoint_iUnion_left.mpr
  intro hi
  exact (Finset.mem_filter.mp hi).2

theorem prefixFreshRegion_mono {d : ℕ} (n : ℕ) (v : Path d) :
    Monotone (fun t : FreshWindowIndex d => (prefixFreshRegion t n v).1) := by
  intro s t hst z hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr
    ⟨hst (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩, hzi⟩

theorem prefixFreshRegion_subset_exterior {d : ℕ} (t : FreshWindowIndex d)
    (n : ℕ) (v : Path d) :
    (prefixFreshRegion t n v).1 ⊆ (closure (pathHistory v n))ᶜ := by
  intro z hz hclosure
  exact Set.disjoint_left.mp ((prefixFreshRegion_disjoint t n v).closure_right
    (prefixFreshRegion_isOpen t n v)) hz hclosure

theorem iUnion_prefixFreshRegion {d : ℕ} (n : ℕ) (v : Path d) :
    (⋃ t : FreshWindowIndex d, (prefixFreshRegion t n v).1) =
      (closure (pathHistory v n))ᶜ := by
  apply Subset.antisymm
  · exact iUnion_subset (fun t => prefixFreshRegion_subset_exterior t n v)
  · intro z hz
    obtain ⟨i, hzi, hi⟩ := exists_freshBasisWindow_subset isClosed_closure.isOpen_compl hz
    have hdisj : Disjoint (freshBasisWindow i).1 (pathHistory v n) :=
      Set.disjoint_left.mpr (fun y hy hyh => hi hy (subset_closure hyh))
    exact mem_iUnion.mpr ⟨{i}, mem_iUnion₂.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self i, hdisj⟩, hzi⟩⟩

theorem eventually_mem_prefixFreshRegion {d : ℕ} (n : ℕ) (v : Path d)
    {z : Space d} (hz : z ∈ (closure (pathHistory v n))ᶜ) :
    ∀ᶠ t : FreshWindowIndex d in atTop, z ∈ (prefixFreshRegion t n v).1 := by
  rw [← iUnion_prefixFreshRegion n v] at hz
  obtain ⟨s, hs⟩ := mem_iUnion.mp hz
  exact (eventually_ge_atTop s).mono (fun t hst => prefixFreshRegion_mono n v hst hs)

/-- The conclusion is exact eventual equality, rather than only convergence of volumes. -/
theorem eventually_count_prefixFreshRegion {d : ℕ} (n : ℕ) (v : Path d)
    (q : Configuration d) (E : PoissonWindow d) :
    ∀ᶠ t : FreshWindowIndex d in atTop,
      configurationCount E (restrictConfiguration (prefixFreshRegion t n v).1 q) =
        configurationCount E (restrictConfiguration (closure (pathHistory v n))ᶜ q) := by
  have hf : ((q.1 ∩ (closure (pathHistory v n))ᶜ) ∩ E.1).Finite :=
    configuration_window_finite (restrictConfiguration (closure (pathHistory v n))ᶜ q) E
  have hevent := eventually_subset_of_finite hf (fun z hz =>
    eventually_mem_prefixFreshRegion n v hz.1.2)
  filter_upwards [hevent] with t ht
  unfold configurationCount restrictConfiguration
  congr 1
  apply Subset.antisymm
  · rintro z ⟨⟨hzq, hzt⟩, hzE⟩
    exact ⟨⟨hzq, prefixFreshRegion_subset_exterior t n v hzt⟩, hzE⟩
  · rintro z hz
    exact ⟨⟨hz.1.1, ht hz⟩, hz.2⟩

theorem measurable_prefixFreshChoice_information {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (start : Space d) (n : ℕ) (t : FreshWindowIndex d) :
    Measurable[greedyPrefixInformation config start n]
      (fun ω => prefixFreshChoice t n (greedyPrefix start n (config ω))) :=
  (measurable_prefixFreshChoice t n).comp (comap_measurable _)

theorem prefixFreshRegion_greedy_disjoint {d : ℕ} (t : FreshWindowIndex d)
    (start : Space d) (n : ℕ) (q : Configuration d) :
    Disjoint (prefixFreshRegion t n (greedyPrefix start n q)).1
      (sweptHistory q.1 start n) := by
  have heq : pathHistory (greedyPrefix start n q) n = sweptHistory q.1 start n :=
    (pathHistory_frozen (greedyPath q.1 start) n).trans (pathHistory_greedyPath q.1 start n)
  rw [← heq]
  exact prefixFreshRegion_disjoint t n (greedyPrefix start n q)

end Capacity
