import Capacity.EscapeHistoryMeasurability
import Capacity.GreedyOpportunityBound
import Capacity.AdaptivePoissonJump
import Capacity.OpportunityLocality

/-! The pre-escapable catalogue is measurable from the revealed path. The set
immediately before insertion of a completed step's endpoint has the same escape
weights and local volumes as the completed history. Thus this distinction does
not require an additional information assumption for integer-time discoveries.
Continuous-reveal predictability and conditional access remain separate tasks. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity

def preEndpointHistory {d : ℕ} (v : Path d) : ℕ → Set (Space d)
  | 0 => {v 0}
  | n + 1 => pathHistory v n ∪ ball (v n) (dist (v n) (v (n + 1)))

theorem pathHistory_succ_eq_insert {d : ℕ} (v : Path d) (n : ℕ) :
    pathHistory v (n + 1) = insert (v (n + 1)) (preEndpointHistory v (n + 1)) := by
  have hc := pathHistory_current_mem v n
  ext z
  simp only [pathHistory, preEndpointHistory, mem_union, mem_singleton_iff, mem_insert_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · subst z; exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))

theorem endpoint_mem_closure_preEndpointHistory {d : ℕ} (v : Path d) (n : ℕ) :
    v n ∈ closure (preEndpointHistory v n) := by
  cases n with
  | zero => exact subset_closure (mem_singleton _)
  | succ n =>
      by_cases hz : dist (v n) (v (n + 1)) = 0
      · have heq := dist_eq_zero.mp hz
        exact subset_closure (Or.inl (heq ▸ pathHistory_current_mem v n))
      · have hp : 0 < dist (v n) (v (n + 1)) := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
        apply closure_mono (show ball (v n) (dist (v n) (v (n + 1))) ⊆
          preEndpointHistory v (n + 1) from subset_union_right)
        rw [← thickening_singleton, closure_thickening hp, cthickening_singleton _ dist_nonneg]
        exact mem_closedBall.mpr (by rw [dist_comm])

theorem closure_preEndpointHistory {d : ℕ} (v : Path d) (n : ℕ) :
    closure (preEndpointHistory v n) = closure (pathHistory v n) := by
  cases n with
  | zero => rfl
  | succ n =>
      rw [pathHistory_succ_eq_insert]
      apply le_antisymm (closure_mono (subset_insert _ _))
      apply closure_minimal _ isClosed_closure
      exact insert_subset (endpoint_mem_closure_preEndpointHistory v (n + 1)) subset_closure

theorem preEndpointHistory_volume_inter {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) (E : Set (Space d)) :
    volume (E ∩ preEndpointHistory v n) = volume (E ∩ pathHistory v n) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  cases n with
  | zero => rfl
  | succ n =>
      rw [pathHistory_succ_eq_insert]
      apply measure_congr
      filter_upwards [insert_ae_eq_self (μ := volume) (v (n + 1))
        (preEndpointHistory v (n + 1))] with z hz
      exact propext (and_congr_right (fun _ => Iff.of_eq hz.symm))

namespace Parameters

theorem obstacle_preEndpointHistory {d : ℕ} (p : Parameters d) (v : Path d) (n : ℕ) :
    p.obstacle (preEndpointHistory v n) = p.obstacle (pathHistory v n) := by
  unfold obstacle
  rw [← cthickening_closure, closure_preEndpointHistory, cthickening_closure]

theorem preEscapable_preEndpointHistory_iff {d : ℕ} (p : Parameters d) (hd : 0 < d)
    (law : FreshLaw d) (q : ℝ≥0∞) (v : Path d) (n : ℕ) (k : GridIndex d) :
    p.preEscapable law (preEndpointHistory v n) q k ↔
      p.preEscapable law (pathHistory v n) q k := by
  simp only [preEscapable, preEndpointHistory_volume_inter hd, escapeWeight,
    p.obstacle_preEndpointHistory]

/-- The active-cell rule at a completed discovery. No cutoff is incorporated:
the opportunity count is subsequently restricted to the desired finite cutoff. -/
def cellDiscovery {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (v : Path d) (n : ℕ) : Prop :=
  ∃ k : GridIndex d, p.preEscapable law (pathHistory v n) q k ∧
    v n ∈ ball (p.gridCenter k) p.L

theorem cellDiscovery_preEndpoint_iff {d : ℕ} (p : Parameters d) (hd : 0 < d)
    (law : FreshLaw d) (q : ℝ≥0∞) (v : Path d) (n : ℕ) :
    (∃ k : GridIndex d, p.preEscapable law (preEndpointHistory v n) q k ∧
      v n ∈ ball (p.gridCenter k) p.L) ↔ p.cellDiscovery law q v n := by
  simp only [cellDiscovery, p.preEscapable_preEndpointHistory_iff hd]

theorem measurableSet_cellDiscovery {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) (n : ℕ) :
    MeasurableSet {v : Path d | p.cellDiscovery law q v n} := by
  simp only [cellDiscovery, Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun k =>
    (p.measurableSet_preEscapable_pathHistory law q n k).inter
      (measurableSet_ball.preimage (measurable_pi_apply n)))

theorem cellDiscovery_frozen {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (v : Path d) (n : ℕ) :
    p.cellDiscovery law q (fun j => v (min j n)) n ↔ p.cellDiscovery law q v n := by
  simp only [cellDiscovery, pathHistory_frozen, min_self]

theorem measurableSet_cellDiscovery_adapted {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (f : Filtration ℕ m₀) (W : Ω → Path d)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n)) (n : ℕ) :
    MeasurableSet[f n] {ω | p.cellDiscovery law q (W ω) n} := by
  have h := (p.measurableSet_cellDiscovery law q n).preimage (measurable_frozenPath f W hW n)
  simpa only [Set.preimage_ofPred_eq, p.cellDiscovery_frozen] using h

theorem measurableSet_cellDiscovery_greedyPrefix {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) {Ω : Type*} (config : Ω → Configuration d)
    (start : Space d) (n : ℕ) :
    MeasurableSet[greedyPrefixInformation config start n]
      {ω | p.cellDiscovery law q (greedyPath (config ω).1 start) n} := by
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨{v : Path d | p.cellDiscovery law q v n}, p.measurableSet_cellDiscovery law q n, ?_⟩
  ext ω
  change p.cellDiscovery law q (fun j => greedyPath (config ω).1 start (min j n)) n ↔ _
  exact p.cellDiscovery_frozen law q (greedyPath (config ω).1 start) n

theorem cellDiscovery_local {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    (law : FreshLaw d) (q : ℝ≥0∞) (v : Path d) (n : ℕ)
    (h : p.cellDiscovery law q v n) : v n ∈ p.enlargedBall := by
  obtain ⟨k, hk, hv⟩ := h
  exact p.local_cell_discovery_mem_enlargedBall hp hk.1 hv

theorem cellDiscovery_greedyPath_iff {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (S : Set (Space d)) (start : Space d) (n : ℕ) :
    p.cellDiscovery law q (greedyPath S start) n ↔
      ∃ k : GridIndex d, p.preEscapable law (sweptHistory S start n) q k ∧
        greedyPath S start n ∈ ball (p.gridCenter k) p.L := by
  simp only [cellDiscovery, pathHistory_greedyPath]

/-- The actual cell catalogue supplies the adaptedness and local-origin premises
of the greedy concentration bound. Conditional access is the remaining probabilistic
premise; this theorem does not assert that access has been proved. -/
theorem cellDiscovery_count_log_tail {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀) (W : Ω → Path d)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n)) (law : FreshLaw d) (q : ℝ≥0∞)
    (τ : Ω → ℕ) (hτ : ∀ ω, 0 < τ ω)
    (hstop : ∀ ω, (τ ω : ℕ∞) ≤ shallowSpendingTime p.R (W ω))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (haccess : ∀ s (B : Set Ω), MeasurableSet[f s] B →
      ENNReal.ofReal α * μ (B ∩ {ω | p.cellDiscovery law q (W ω) s}) ≤
        μ (B ∩ {ω | p.cellDiscovery law q (W ω) s} ∩
          {ω | countingSuccess (W ω) p.enlargedBall (ball 0 ((1 - 3 / (d : ℝ)) * p.R))
            ⌈40 * p.r ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊ s})) :
    μ {ω | ⌈8 * Real.log p.T ^ 3 / α⌉₊ ≤
      (keptOpportunities (p.cellDiscovery law q (W ω)) ⌈40 * p.r ^ 2⌉₊ (τ ω)).card} ≤
      ENNReal.ofReal (Real.exp (-(Real.log p.T ^ 3))) :=
  p.greedy_opportunity_count_log_tail hp μ f W hW
    (fun ω => p.cellDiscovery law q (W ω))
    (p.measurableSet_cellDiscovery_adapted law q f W hW)
    (fun ω n => p.cellDiscovery_local hp law q (W ω) n)
    τ hτ hstop hα0 hα1 haccess

end Parameters

theorem UnitPoissonCountLaw.cellDiscovery_nullMeasurable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (p : Parameters d)
    (law : Parameters.FreshLaw d) (q : ℝ≥0∞) (start : Space d) (n : ℕ) :
    NullMeasurableSet {ω | p.cellDiscovery law q (greedyPath (config ω).1 start) n} μ :=
  hProcess.prefix_event_nullMeasurable start n
    (p.measurableSet_cellDiscovery_greedyPrefix law q config start n)

end Capacity
