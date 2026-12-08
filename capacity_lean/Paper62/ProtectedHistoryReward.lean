import Paper62.ProtectedRecordReward
import Paper62.ProtectedTerminalPolicy

/-! The completed-history Bellman inequality on page 9, at each
legal global action and for each fixed history. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical

namespace Capacity.Paper62

def projectedHistory {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n) : QueryHistory d n :=
  fun k => (h k).project D

theorem measurable_projectedHistory {d n : ℕ} {D : Set (Space d)} (mD : MeasurableSet D) :
    Measurable (projectedHistory (n := n) D) := measurable_pi_lambda _ fun k =>
  (ProtectedQuery.measurable_project mD).comp (measurable_pi_apply k)

theorem projectedHistory_snoc {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n) (q : ProtectedQuery d) :
    projectedHistory D (Fin.snoc h q) = Fin.snoc (projectedHistory D h) (q.project D) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [projectedHistory]

def nextQueryReward {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cfg : Ω → Configuration d) (D : Set (Space d)) (v : QueryHistory d (n+1) → ℝ)
    (p : QueryHistory d n × (Space d × ℝ≥0)) : ℝ :=
  ∫ ω, v (Fin.snoc p.1 (queryRecord p.2.1 p.2.2
    (protectedSearch (unseenRegion D p.1) p.2.1 p.2.2 (cfg ω)))) ∂μ

theorem nextQueryReward_bounds {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (cfg : Ω → Configuration d) (D : Set (Space d))
    {v : QueryHistory d (n+1) → ℝ} (hv : ∀ x, v x ∈ Icc 0 1) (p : QueryHistory d n × (Space d × ℝ≥0)) :
    nextQueryReward μ cfg D v p ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (fun _ => (hv _).1),?_⟩
  simpa [nextQueryReward] using integral_mono_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun ω => (hv (Fin.snoc p.1 (queryRecord p.2.1 p.2.2
      (protectedSearch (unseenRegion D p.1) p.2.1 p.2.2 (cfg ω))))).1)
    (integrable_const (1:ℝ)) (Filter.Eventually.of_forall fun _ => (hv _).2)

private theorem local_action_cutoff {d n : ℕ} {D V : Set (Space d)} (hs : V ⊆ D)
    {h : QueryHistory d n} {a : Space d × ℝ≥0} (ha : (h,a) ∈ admissibleQueryAction D n)
    {l : ℝ≥0} (hl : (l:ℝ) ∈ feasibleQueryRadii V a.1) :
    (projectedHistory V h,(a.1,l)) ∈ admissibleQueryAction V n := by
  cases n with
  | zero => exact hl
  | succ n => exact ⟨ProtectedQuery.project_nextCenter hs ha.1,hl⟩

private theorem feasible_projected_cutoff {d n : ℕ} {D V : Set (Space d)} (hs : V ⊆ D)
    {h : QueryHistory d n} {a : Space d × ℝ≥0} (ha : (h,a) ∈ admissibleQueryAction D n) :
    (a.2:ℝ) ∈ feasibleQueryRadii V a.1 := by
  have hl : (a.2:ℝ) ∈ feasibleQueryRadii D a.1 := by cases n with
    | zero => exact ha
    | succ n => exact ha.2
  exact ⟨a.2.2,fun hv => by
    obtain ⟨w,hw,hr⟩ := hl.2 (hs hv)
    exact ⟨w,fun hv' => hw (hs hv'),hr⟩⟩

theorem admissible_projected_action {d n : ℕ} {D V : Set (Space d)} (hs : V ⊆ D)
    {h : QueryHistory d n} {a : Space d × ℝ≥0} (ha : (h,a) ∈ admissibleQueryAction D n) :
    (projectedHistory V h,a) ∈ admissibleQueryAction V n :=
  local_action_cutoff hs ha (feasible_projected_cutoff hs ha)

/-- From any completed global history, the fresh Poisson law of the
next projected histories contracts the product of the local one-step
Bellman values. The input values can be universally measurable. -/
theorem protected_history_reward_product {d n : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (I : Finset ι) (D : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i))
    (hb : ∀ i, Bornology.IsBounded (D i)) (hdj : (I : Set ι).PairwiseDisjoint D)
    (h : QueryHistory d n) (a : Space d × ℝ≥0) (ha : (h,a) ∈ admissibleQueryAction (⋃ j ∈ I, D j) n)
    (v : ι → QueryHistory d (n+1) → ℝ) (mv : ∀ i (ρ : Measure (QueryHistory d (n+1))),
      IsProbabilityMeasure ρ → AEMeasurable (v i) ρ) (hv : ∀ i x, v i x ∈ Icc 0 1) :
    nextQueryReward μ cfg (⋃ j ∈ I, D j) (fun x => ∏ i ∈ I, v i (projectedHistory (D i) x)) (h,a) ≤
      ∏ i ∈ I, continuationValue (admissibleQueryAction (D i) n) (nextQueryReward μ cfg (D i) (v i))
        (projectedHistory (D i) h) := by
  let := hp.isProbabilityMeasure
  let H (i : ι) := projectedHistory (D i) h
  let U (i : ι) := unseenRegion (D i) (H i)
  let append (i : ι) (q : ProtectedQuery d) : QueryHistory d (n+1) := Fin.snoc (H i) q
  let f (i : ι) (q : ProtectedQuery d) := v i (append i q)
  have mappend (i : ι) : Measurable (append i) := ProtectedPolicy.measurable_snoc_history measurable_const measurable_id
  have mf (i : ι) (ρ : Measure (ProtectedQuery d)) (hr : IsProbabilityMeasure ρ) : AEMeasurable (f i) ρ :=
    (mv i _ (Measure.isProbabilityMeasure_map (mappend i).aemeasurable)).comp_aemeasurable (mappend i).aemeasurable
  have sub (i : ι) : U i ⊆ D i := fun _ hw => hw.1
  have localSub (i : ι) (hi : i ∈ I) : D i ⊆ ⋃ j ∈ I, D j := fun w hw => mem_iUnion₂.mpr ⟨i,hi,hw⟩
  have hl (i : ι) (hi : i ∈ I) := feasible_projected_cutoff (localSub i hi) ha
  have mU (i : ι) : MeasurableSet (U i) := (measurableSet_unseenRegion (hD i).measurableSet).preimage
    (measurable_const.prodMk measurable_id)
  have split : unseenRegion (⋃ j ∈ I, D j) h = ⋃ j ∈ I, U j := by
    ext w
    constructor
    · rintro ⟨hw,ht⟩
      obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp hw
      exact mem_iUnion₂.mpr ⟨i,hi,hw,ht⟩
    · intro hw
      obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp hw
      exact ⟨localSub i hi hwi.1,hwi.2⟩
  have bound := protected_record_reward_product hp hc hd I D U hD mU (fun i => (hb i).subset (sub i))
    sub hdj a.1 a.2 hl f mf (fun i q => hv i (append i q))
  let Q (i : ι) (s : Space d × ℝ≥0) := nextQueryReward μ cfg (D i) (v i) (H i,s)
  let cut (i : ι) := (fun l : ℝ≥0 => Q i (a.1,l)) '' {l : ℝ≥0 | (l:ℝ) ∈ feasibleQueryRadii (D i) a.1}
  let acts (i : ι) := Q i '' {s | (H i,s) ∈ admissibleQueryAction (D i) n}
  have bcut (i : ι) : BddAbove (cut i) := ⟨1,by
    rintro _ ⟨l,_,rfl⟩; exact (nextQueryReward_bounds μ cfg (D i) (hv i) (H i,(a.1,l))).2⟩
  have bacts (i : ι) : BddAbove (acts i) := ⟨1,by
    rintro _ ⟨s,_,rfl⟩; exact (nextQueryReward_bounds μ cfg (D i) (hv i) (H i,s)).2⟩
  unfold nextQueryReward
  simp_rw [projectedHistory_snoc,split]
  apply bound.trans (Finset.prod_le_prod ?_ ?_)
  · intro i hi
    exact (nextQueryReward_bounds μ cfg (D i) (hv i) (H i,a)).1.trans (le_csSup (bcut i) ⟨a.2,hl i hi,rfl⟩)
  · intro i hi
    change sSup (cut i) ≤ sSup (acts i)
    have ne : (cut i).Nonempty := ⟨_,a.2,hl i hi,rfl⟩
    apply csSup_le ne
    rintro _ ⟨l,hl',rfl⟩
    exact le_csSup (bacts i) ⟨(a.1,l),local_action_cutoff (localSub i hi) ha hl',rfl⟩

end Capacity.Paper62
