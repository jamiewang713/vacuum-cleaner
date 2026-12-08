import Paper62.EscapeLevelBounds

/-! The discovery count in a deterministic Borel region, including a
stop during an unfinished query (page 11). -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {D : Set (Space d)}

private theorem sweep_subset_closure {n : ℕ} (h : QueryHistory d n) : completedSweep D h ⊆ closure D := by
  intro w hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  exact hi.1

/-- With a constant spatial mark, the volume is the measure of the
explored part of the region inside the open search domain. -/
theorem regional_marked_volume (π : ProtectedPolicy d D E) (mD : MeasurableSet D)
    (hb : Bornology.IsBounded D) {Q : Set (Space d)} (mQ : MeasurableSet Q)
    (e : E) (q : Configuration d) (n : ℕ) :
    (markedTotals D (fun _ _ => Q) n (e,π.history e q n)).1 =
      volume.real ((D ∩ Q) ∩ completedSweep D (π.history e q n)) := by
  induction n with
  | zero => simp [markedTotals,completedSweep]
  | succ n ih =>
    let h := π.history e q n
    let a := π.queryTrace e q n
    let P := (D ∩ Q) ∩ completedSweep D h
    let W := (unseenRegion D h ∩ Q) ∩ closedBall a.center a.radius
    change (markedTotals D _ (n+1) (e,Fin.snoc h a)).1 = _
    rw [markedTotals_snoc]
    change (markedTotals D _ n (e,h)).1 + volume.real W =
      volume.real ((D ∩ Q) ∩ completedSweep D (Fin.snoc h a))
    rw [completedSweep_snoc,ih]
    have eq : (D ∩ Q) ∩ prospectiveSweep D h a.center a.radius = P ∪ W := by
      ext w
      simp only [P,W,prospectiveSweep,unseenRegion_eq_diff_completedSweep,mem_inter_iff,mem_union,mem_sdiff]
      constructor
      · rintro ⟨⟨hw,hq⟩,hprev|⟨_,hr⟩⟩
        · exact Or.inl ⟨⟨hw,hq⟩,hprev⟩
        · by_cases hs : w ∈ completedSweep D h
          · exact Or.inl ⟨⟨hw,hq⟩,hs⟩
          · exact Or.inr ⟨⟨⟨hw,hs⟩,hq⟩,hr⟩
      · rintro (⟨hp,hs⟩|⟨⟨⟨hd,_⟩,hq⟩,hr⟩)
        · exact ⟨hp,Or.inl hs⟩
        · exact ⟨⟨hd,hq⟩,Or.inr ⟨subset_closure hd,hr⟩⟩
    have disj : Disjoint P W := Set.disjoint_left.mpr fun _ hp hw =>
      (unseenRegion_eq_diff_completedSweep D h ▸ hw.1.1).2 hp.2
    have mW : MeasurableSet W := by
      dsimp [W]
      rw [unseenRegion_eq_diff_completedSweep]
      exact (((mD.diff (isClosed_completedSweep D h).measurableSet).inter mQ).inter measurableSet_closedBall)
    rw [eq,measureReal_union disj mW (hb.subset (fun _ (hw : _ ∈ P) => hw.1.1)).measure_lt_top.ne
      (hb.subset (fun _ (hw : _ ∈ W) => (unseenRegion_eq_diff_completedSweep D h ▸ hw.1.1).1)).measure_lt_top.ne]

theorem regional_marked_count (π : ProtectedPolicy d D E) (Q : Set (Space d))
    (e : E) (q : Configuration d) (n : ℕ) :
    (markedTotals D (fun _ _ => Q) n (e,π.history e q n)).2 = protectedCount (π.queryTrace e q) n Q := by
  induction n with
  | zero => simp [markedTotals,protectedCount]
  | succ n ih =>
    let h := π.history e q n
    let a := π.action n (e,h)
    let O := protectedSearch (unseenRegion D h) a.1 a.2 q
    change (markedTotals D _ (n+1) (e,Fin.snoc h (queryRecord a.1 a.2 O))).2 = _
    rw [markedTotals_snoc]
    simp only [protectedCount,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_range_succ] at ih ⊢
    change (markedTotals D _ n (e,h)).2 + _ = _ + _
    rw [show (markedTotals D _ n (e,h)).2 = _ from ih]
    congr 1
    change queryMarkedCount (unseenRegion D h ∩ Q) (queryRecord a.1 a.2 O).outcome =
      if ∃ w ∈ Q, (queryRecord a.1 a.2 O).discovery = some w then 1 else 0
    cases he : O with
    | inr u => cases u; simp [queryMarkedCount,ProtectedQuery.outcome,queryRecord]
    | inl w =>
      have hw := (protectedSearch_hit_spec (show protectedSearch (unseenRegion D h) a.1 a.2 q = .inl w from he)).1.1.2.1
      by_cases hq : w ∈ Q <;> simp [queryMarkedCount,ProtectedQuery.outcome,queryRecord,indicator,hw,hq]

/-- At the final radius the discovery of that query is included.
Before it, only the previous completed discoveries contribute. -/
def partialCount (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (n : ℕ) (l : ℝ) (Q : Set (Space d)) :=
  protectedCount (π.queryTrace e q) (if l = (π.queryTrace e q n).radius then n+1 else n) Q

theorem regional_discovery_bound {μ : Measure Ω} {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (mD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] {Q : Set (Space d)} (mQ : MeasurableSet Q) (u : ℝ) :
    (ν.prod μ) {v | ∃ (n : ℕ) (l : ℝ), l ∈ Icc 0 ((π.queryTrace v.1 (cfg v.2) n).radius:ℝ) ∧
      (Real.exp 1-1)*volume.real (π.partialHistory v.1 (cfg v.2) n l ∩ Q) + u <
        π.partialCount v.1 (cfg v.2) n l Q} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  let mark : QueryMark d E := fun _ _ => Q
  have mm (k : ℕ) : MeasurableSet {p : (E × QueryHistory d k) × Space d | p.2 ∈ mark k p.1} :=
    mQ.preimage measurable_snd
  apply le_trans (measure_mono ?_) (π.marked_play_maximal hp hc hd mD hb ν mm 1 u)
  rintro v ⟨n,l,_,hex⟩
  let e := v.1
  let q := cfg v.2
  let k := if l = (π.queryTrace e q n).radius then n+1 else n
  let F := π.partialHistory e q n l
  have cover : completedSweep D (π.history e q k) ⊆ F := by
    by_cases he : l = (π.queryTrace e q n).radius
    · rw [show k = n+1 from if_pos he]
      change completedSweep D (Fin.snoc _ _) ⊆ _
      rw [completedSweep_snoc]
      change prospectiveSweep D _ _ _ ⊆ prospectiveSweep D _ _ l
      rw [he]
      exact Subset.rfl
    · rw [show k = n from if_neg he]
      exact subset_union_left
  have sub : F ⊆ closure D := fun _ hw =>
    hw.elim (fun h => sweep_subset_closure _ h) (fun h => h.1)
  have vol : volume.real ((D ∩ Q) ∩ completedSweep D (π.history e q k)) ≤ volume.real (F ∩ Q) :=
    measureReal_mono (fun _ hw => ⟨cover hw.2,hw.1.2⟩) (hb.closure.subset (inter_subset_left.trans sub)).measure_lt_top.ne
  refine ⟨k,?_⟩
  change u ≤ (1-Real.exp 1)*(markedTotals D (fun _ _ => Q) k (e,π.history e q k)).1 +
    1*(markedTotals D (fun _ _ => Q) k (e,π.history e q k)).2
  rw [regional_marked_volume π mD hb mQ,regional_marked_count]
  change (Real.exp 1-1)*volume.real (F ∩ Q)+u < (protectedCount (π.queryTrace e q) k Q:ℝ) at hex
  nlinarith only [hex,mul_le_mul_of_nonneg_left vol (sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)))]

end Capacity.Paper62.ProtectedPolicy
