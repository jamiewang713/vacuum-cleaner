import Paper62.EscapeLevelBounds

/-! Accounting for first exposure and for query centers in a fixed
neighborhood of grid points that qualify at a later partial history. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

theorem completedSweep_history_mono (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) :
    Monotone (fun n => completedSweep D (π.history e q n)) := by
  apply monotone_nat_of_le_succ
  intro n
  change completedSweep D _ ⊆ completedSweep D (Fin.snoc _ _)
  rw [completedSweep_snoc]
  exact subset_union_left

omit [MeasurableSpace E] in
private theorem exposure_step (D Y : Set (Space d)) (hY : Y ⊆ D) (mark : QueryMark d E)
    {n : ℕ} (t : E × QueryHistory d n) (c : Space d) (r : ℝ)
    (active : Y ∩ closedBall c r ⊆ mark n t) :
    volume (Y ∩ prospectiveSweep D t.2 c r) ≤ volume (Y ∩ completedSweep D t.2) +
      volume (newlyMarked D mark t ∩ closedBall c r) := by
  apply (measure_mono (t := (Y ∩ completedSweep D t.2) ∪ (newlyMarked D mark t ∩ closedBall c r)) ?_).trans
    (measure_union_le _ _)
  rintro z ⟨hy,hz⟩
  by_cases ho : z ∈ completedSweep D t.2
  · exact Or.inl ⟨hy,ho⟩
  · have hr := (hz.resolve_left ho).2
    exact Or.inr ⟨⟨unseenRegion_eq_diff_completedSweep D t.2 ▸ ⟨hY hy,ho⟩,active ⟨hy,hr⟩⟩,hr⟩

private theorem completed_exposure_volume (π : ProtectedPolicy d D E) (hb : Bornology.IsBounded D)
    (e : E) (q : Configuration d) (Y : Set (Space d)) (hY : Y ⊆ D) (mark : QueryMark d E) (n : ℕ)
    (active : ∀ k < n, Y ∩ closedBall (π.queryTrace e q k).center (π.queryTrace e q k).radius ⊆ mark k (e,π.history e q k)) :
    volume (Y ∩ completedSweep D (π.history e q n)) ≤ ENNReal.ofReal (markedTotals D mark n (e,π.history e q n)).1 := by
  induction n with
  | zero => simp [completedSweep,markedTotals]
  | succ n ih =>
    let h := π.history e q n
    let a := π.queryTrace e q n
    let W := newlyMarked D mark (e,h) ∩ closedBall a.center a.radius
    have hf : volume W ≠ ∞ := (hb.subset (fun z (hz : z ∈ W) => hz.1.1.1)).measure_lt_top.ne
    change volume (Y ∩ completedSweep D (Fin.snoc h a)) ≤ ENNReal.ofReal (markedTotals D mark (n+1) (e,Fin.snoc h a)).1
    rw [completedSweep_snoc,markedTotals_snoc]
    change _ ≤ ENNReal.ofReal ((markedTotals D mark n (e,h)).1 + volume.real W)
    rw [ENNReal.ofReal_add (markedTotals_volume_nonneg ..) measureReal_nonneg,Measure.real,ENNReal.ofReal_toReal hf]
    exact (exposure_step D Y hY mark (e,h) a.center a.radius (active n n.lt_succ_self)).trans
      (add_le_add (ih fun k hk => active k (Nat.lt_succ_of_lt hk)) le_rfl)

theorem partial_exposure_volume (π : ProtectedPolicy d D E) (hb : Bornology.IsBounded D)
    (e : E) (q : Configuration d) (Y : Set (Space d)) (hY : Y ⊆ D) (mark : QueryMark d E)
    (n : ℕ) {l : ℝ} (hl : l ≤ (π.queryTrace e q n).radius)
    (active : ∀ k < n, Y ∩ closedBall (π.queryTrace e q k).center (π.queryTrace e q k).radius ⊆ mark k (e,π.history e q k))
    (partialActive : Y ∩ closedBall (π.queryTrace e q n).center l ⊆ mark n (e,π.history e q n)) :
    volume (Y ∩ π.partialHistory e q n l) ≤ ENNReal.ofReal (markedTotals D mark (n+1) (e,π.history e q (n+1))).1 := by
  let h := π.history e q n
  let a := π.queryTrace e q n
  let W := newlyMarked D mark (e,h) ∩ closedBall a.center a.radius
  have hf : volume W ≠ ∞ := (hb.subset (fun z (hz : z ∈ W) => hz.1.1.1)).measure_lt_top.ne
  change _ ≤ ENNReal.ofReal (markedTotals D mark (n+1) (e,Fin.snoc h a)).1
  rw [markedTotals_snoc]
  change _ ≤ ENNReal.ofReal ((markedTotals D mark n (e,h)).1 + volume.real W)
  rw [ENNReal.ofReal_add (markedTotals_volume_nonneg ..) measureReal_nonneg,Measure.real,ENNReal.ofReal_toReal hf]
  exact (exposure_step D Y hY mark (e,h) a.center l partialActive).trans
    (add_le_add (π.completed_exposure_volume hb e q Y hY mark n active)
      (measure_mono (inter_subset_inter_right _ (closedBall_subset_closedBall hl))))

/-- Among the first n+1 query centers in Y, each center after the
initial one is charged to the preceding active hit. A miss restarts
outside the protected domain. -/
theorem centers_le_marked_count (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (Y : Set (Space d)) (hY : Y ⊆ D) (mark : QueryMark d E) (n : ℕ)
    (active : ∀ k < n, Y ∩ closedBall (π.queryTrace e q k).center (π.queryTrace e q k).radius ⊆ mark k (e,π.history e q k)) :
    ((Finset.range (n+1)).filter (fun k => (π.queryTrace e q k).center ∈ Y)).card ≤
      1+(markedTotals D mark n (e,π.history e q n)).2 := by
  induction n with
  | zero => simpa [markedTotals] using (Finset.card_filter_le (Finset.range 1) (fun k => (π.queryTrace e q k).center ∈ Y))
  | succ n ih =>
    let h := π.history e q n
    let a := π.action n (e,h)
    let t := π.queryTrace e q n
    let c := (π.queryTrace e q (n+1)).center
    have old := ih (fun k hk => active k (Nat.lt_succ_of_lt hk))
    have next : t.NextCenter D c := by
      change (π.queryTrace e q n).NextCenter D (π.queryTrace e q (n+1)).center
      rw [π.queryTrace_center e q (n+1)]
      have hn := π.next_center n (e,π.history e q (n+1))
      simpa only [queryTrace,history,Fin.snoc_last] using hn
    change _ ≤ 1+(markedTotals D mark (n+1) (e,Fin.snoc h t)).2
    rw [markedTotals_snoc]
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter] at old ⊢
    rw [Finset.sum_range_succ]
    change _ + (if c ∈ Y then 1 else 0) ≤ 1+((markedTotals D mark n (e,h)).2+(markedIncrement D mark (e,h) t).2)
    by_cases hy : c ∈ Y
    · have hi : 1 ≤ (markedIncrement D mark (e,h) t).2 := by
        change (queryRecord a.1 a.2 (protectedSearch (unseenRegion D h) a.1 a.2 q)).NextCenter D c at next
        cases ho : protectedSearch (unseenRegion D h) a.1 a.2 q with
        | inr u =>
          cases u
          rw [ho] at next
          exact (next (hY hy)).elim
        | inl w =>
          rw [ho] at next
          have ec : c = w := next
          have hw : w ∈ Y := ec ▸ hy
          have ht : t = queryRecord a.1 a.2 (.inl w) := congrArg (queryRecord a.1 a.2) ho
          have hball : w ∈ closedBall t.center t.radius := by
            rw [ht]
            exact mem_closedBall.mpr (by rw [dist_comm]; exact le_rfl)
          have hm : w ∈ newlyMarked D mark (e,h) := ⟨(protectedSearch_hit_spec ho).1.1.2.1,active n n.lt_succ_self ⟨hw,hball⟩⟩
          simp [markedIncrement,ht,queryRecord,ProtectedQuery.outcome,queryMarkedCount,hm]
      rw [if_pos hy]
      exact (Nat.add_le_add old hi).trans_eq (Nat.add_assoc ..)
    · rw [if_neg hy]
      exact (Nat.add_le_add old (Nat.zero_le _)).trans_eq (Nat.add_assoc ..)

end Capacity.Paper62.ProtectedPolicy
