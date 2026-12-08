import Paper62.BaseOverlapTrial
import Paper62.CutLikelihood

/-! Overlap with the prefix at a deterministic cut. The growth after an
intermediate time is bounded by the overlap with its whole prefix. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62
variable {d : ℕ}

theorem openSearchHistory_mono (v : Path d) : Monotone (openSearchHistory v) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem openSearchHistory_bounded (v : Path d) (n : ℕ) : Bornology.IsBounded (openSearchHistory v n) := by
  induction n with
  | zero => exact Bornology.isBounded_empty
  | succ n ih => exact ih.union isBounded_ball

theorem openSearchHistory_append (v : Path d) (t m : ℕ) :
    openSearchHistory v (t+m) = openSearchHistory v t ∪ openSearchHistory (fun i => v (t+i)) m := by
  induction m with
  | zero => simp [openSearchHistory]
  | succ m ih =>
    change openSearchHistory v (t+m) ∪ ball (v (t+m)) (dist (v (t+m)) (v (t+m+1))) = _
    rw [ih,union_assoc]
    rfl

def cutOverlap (v : Path d) (t n : ℕ) :=
  volume.real (openSearchHistory v t ∩ openSearchHistory (fun i => v (t+i)) (n-t))

theorem measurable_pair_overlap (t m : ℕ) :
    Measurable (fun p : Path d × Path d => volume.real (openSearchHistory p.1 t ∩ openSearchHistory p.2 m)) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure (Space d)))
    (((measurableSet_openSearchHistory t).preimage (measurable_fst.fst.prodMk measurable_snd)).inter
      ((measurableSet_openSearchHistory m).preimage (measurable_fst.snd.prodMk measurable_snd)))).ennreal_toReal

theorem measurable_cutOverlap (t n : ℕ) : Measurable (fun v : Path d => cutOverlap v t n) :=
  (measurable_pair_overlap t (n-t)).comp
    (measurable_id.prodMk (measurable_pi_lambda _ fun i => measurable_pi_apply (t+i)))

theorem cutOverlap_prefix_congr {v w : Path d} {t n : ℕ} (h : ∀ i ≤ n, v i = w i) :
    cutOverlap v t n = cutOverlap w t n := by
  by_cases ht : t ≤ n
  · unfold cutOverlap
    rw [openSearchHistory_congr (j := t) (fun i hi => h i (hi.trans ht)),
      openSearchHistory_congr (v := fun i => v (t+i)) (w := fun i => w (t+i))
        (j := n-t) (fun i hi => h _ (by omega))]
  · simp [cutOverlap,Nat.sub_eq_zero_of_le (by omega : n ≤ t),openSearchHistory]

theorem cutOverlap_mono (v : Path d) (t : ℕ) : Monotone (cutOverlap v t) := by
  intro i j hij
  exact measureReal_mono (inter_subset_inter_right _ (openSearchHistory_mono _ (Nat.sub_le_sub_right hij t)))
    ((openSearchHistory_bounded v t).subset inter_subset_left).measure_lt_top.ne

theorem cutOverlap_split_le (v : Path d) {t a b : ℕ} (ht : t ≤ a) (ha : a ≤ b) :
    cutOverlap v t b ≤ cutOverlap v t a + cutOverlap v a b := by
  have eq : openSearchHistory (fun i => v (t+i)) (b-t) =
      openSearchHistory (fun i => v (t+i)) (a-t) ∪ openSearchHistory (fun i => v (a+i)) (b-a) := by
    rw [show b-t = (a-t)+(b-a) by omega,openSearchHistory_append]
    simp only [← Nat.add_assoc,Nat.add_sub_of_le ht]
  unfold cutOverlap
  rw [eq,inter_union_distrib_left]
  apply (measureReal_union_le ..).trans
  apply add_le_add le_rfl
  exact measureReal_mono (inter_subset_inter_left _ (openSearchHistory_mono v ht))
    ((openSearchHistory_bounded v a).subset inter_subset_left).measure_lt_top.ne

theorem cutOverlap_step_le (v : Path d) {t n : ℕ} (ht : t ≤ n) :
    cutOverlap v t (n+1) ≤ cutOverlap v t n +
      volume.real (ball (v n) (dist (v n) (v (n+1))) ∩ openSearchHistory v t) := by
  unfold cutOverlap
  rw [show n+1-t = (n-t)+1 by omega,openSearchHistory,inter_union_distrib_left]
  simp only [← Nat.add_assoc,Nat.add_sub_of_le ht]
  rw [inter_comm (openSearchHistory v t) (ball _ _)]
  exact measureReal_union_le .. 

theorem greedy_tip_outside_openHistory {S : Set (Space d)} (hl : LocallyFiniteConfiguration S)
    (hi : S.Infinite) (x : Space d) (n : ℕ) : greedyPath S x n ∉ openSearchHistory (greedyPath S x) n := by
  rw [openSearchHistory_eq_union]
  rintro h
  obtain ⟨i,hi',hy⟩ := mem_iUnion₂.mp h
  exact (mem_ball.mp hy).not_ge (greedy_old_radius_le_distance hl hi x (Finset.mem_range.mp hi'))

end Capacity.Paper62
