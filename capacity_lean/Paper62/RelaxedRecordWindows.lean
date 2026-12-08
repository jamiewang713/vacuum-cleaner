import Paper62.RelaxedRestart

/-! Transfer the ordinary relaxation quota to records observed through a finite time. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

theorem free_mass_congr_prefix {V W : Path d} {n : ℕ} (agree : ∀ i ≤ n, V i = W i) (A : Set (Space d)) :
    protectedMass univ (freeQuery V) n A = protectedMass univ (freeQuery W) n A := by
  have q (i : ℕ) (hi : i ∈ Finset.range n) : freeQuery V i = freeQuery W i := by
    have lt := Finset.mem_range.mp hi
    simp only [freeQuery,agree i lt.le,agree (i+1) lt]
  have hist : protectedHistory univ (freeQuery V) n = protectedHistory univ (freeQuery W) n := by
    unfold protectedHistory
    apply iUnion_congr; intro i
    apply iUnion_congr; intro hi
    rw [q i hi]
  unfold protectedMass protectedCount
  rw [hist]
  congr 2
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  rw [q i hi]

theorem relaxedFreeRecord_congr {r v : Demon.Record d} {k : ℕ}
    (centers : ∀ i < k, r.1 i = v.1 i) (ends : ∀ i ≤ k, r.2 i = v.2 i) (s₀ : ℝ) :
    relaxedFreeRecord r k s₀ ↔ relaxedFreeRecord v k s₀ := by
  have hc : (∀ i < k, r.1 i = r.2 i) ↔ (∀ i < k, v.1 i = v.2 i) := by
    apply forall_congr'; intro i
    apply forall_congr'; intro hi
    rw [centers i hi,ends i hi.le]
  simp only [relaxedFreeRecord,hc,ends k le_rfl,openSearchHistory_congr ends,free_mass_congr_prefix ends]

theorem relaxedFreeRecord_of_observed_eq {r v : Demon.Record d} {k m : ℕ} (hk : k ≤ m)
    (same : Demon.observed m r = Demon.observed m v) (s₀ : ℝ) :
    relaxedFreeRecord r k s₀ ↔ relaxedFreeRecord v k s₀ := by
  apply relaxedFreeRecord_congr
  · intro i hi
    simpa only [Demon.observed,if_pos (hi.trans_le hk)] using congrArg (fun a : Demon.Record d => a.1 i) same
  · intro i hi
    simpa only [Demon.observed,min_eq_left (hi.trans hk)] using congrArg (fun a : Demon.Record d => a.2 i) same

def recordRelaxationWindow (r : Demon.Record d) (b s₀ δ : ℝ) (u L : ℕ) : Prop :=
  (∀ j < L, dist (r.2 (u+j)) (r.2 (u+j+1)) ≤ 4*max s₀ (⌈b^δ⌉₊:ℝ)) ∧
  min L ⌈0.9*(L:ℝ)+1⌉₊ ≤ ((Finset.range L).filter fun j => relaxedFreeRecord r (u+j+1) s₀).card

theorem measurableSet_recordRelaxationWindow (b s₀ δ : ℝ) (u L : ℕ) :
    MeasurableSet {r : Demon.Record d | recordRelaxationWindow r b s₀ δ u L} := by
  simp only [recordRelaxationWindow,ofPred_and]
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (((measurable_pi_apply (u+j)).comp measurable_snd).dist
        ((measurable_pi_apply (u+j+1)).comp measurable_snd)) measurable_const
  · apply measurableSet_le (measurable_const (a:=min L ⌈0.9*(L:ℝ)+1⌉₊))
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
      (measurableSet_relaxedFreeRecord (u+j+1) s₀) measurable_const measurable_const

/-- All landing tests and jump bounds transfer even for a window ending exactly
at the terminal observation. -/
theorem record_window_of_original {S : Set (Space d)} (hl : LocallyFiniteConfiguration S) (hi : S.Infinite)
    (x : Space d) (m u L : ℕ) (len : u+L ≤ m) (b s₀ δ : ℝ) :
    freeRelaxationWindow (greedyPath S x) b s₀ δ u L →
    recordRelaxationWindow (Demon.observed m (Demon.record S (Demon.stay univ Unit) () x m)) b s₀ δ u L := by
  intro window
  rw [Demon.observed_stay_eq_diagonal hl hi]
  let W := greedyPath S x
  have ends (i : ℕ) (h : i ≤ m) : (Demon.observed m (W,W)).2 i = W i := by simp [Demon.observed,min_eq_left h]
  constructor
  · intro j hj
    change dist ((Demon.observed m (W,W)).2 _) ((Demon.observed m (W,W)).2 _) ≤ _
    rw [ends _ (by omega),ends _ (by omega)]
    exact window.1 j hj
  · apply window.2.trans (Finset.card_le_card ?_)
    intro j hj
    obtain ⟨jr,good⟩ := Finset.mem_filter.mp hj
    have jl := Finset.mem_range.mp jr
    refine Finset.mem_filter.mpr ⟨jr,?_⟩
    apply (relaxedFreeRecord_of_observed_eq (r:=Demon.observed m (W,W)) (v:=(W,W)) (by omega : u+j+1≤m)
      (Demon.observed_nested le_rfl _) s₀).mpr
    exact ⟨fun _ _ => rfl,greedy_tip_outside_openHistory hl hi x _,good⟩

/-- The two sets of relaxed landing offsets share an element. -/
theorem common_relaxed_landing {r v : Demon.Record d} {b s₀ δ : ℝ} {u a L : ℕ} (hL : 0 < L)
    (hr : recordRelaxationWindow r b s₀ δ u L) (hv : recordRelaxationWindow v b s₀ δ a L) :
    ∃ j < L, relaxedFreeRecord r (u+j+1) s₀ ∧ relaxedFreeRecord v (a+j+1) s₀ := by
  let R := (Finset.range L).filter fun j => relaxedFreeRecord r (u+j+1) s₀
  let V := (Finset.range L).filter fun j => relaxedFreeRecord v (a+j+1) s₀
  have quota : L < 2 * min L ⌈0.9*(L:ℝ)+1⌉₊ := by
    by_cases hl : L ≤ ⌈0.9*(L:ℝ)+1⌉₊
    · rw [min_eq_left hl]; omega
    · rw [min_eq_right (le_of_not_ge hl)]
      have ceil := Nat.le_ceil (0.9*(L:ℝ)+1)
      exact_mod_cast (show (L:ℝ) < 2*(⌈0.9*(L:ℝ)+1⌉₊:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) L])
  have cr : min L ⌈0.9*(L:ℝ)+1⌉₊ ≤ R.card := hr.2
  have cv : min L ⌈0.9*(L:ℝ)+1⌉₊ ≤ V.card := hv.2
  have cu : (R ∪ V).card ≤ L := by
    simpa using Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
      R ∪ V ⊆ Finset.range L)
  have add := Finset.card_union_add_card_inter R V
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (R ∩ V).card)
  obtain ⟨hr,hv⟩ := Finset.mem_inter.mp hj
  exact ⟨j,Finset.mem_range.mp (Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2,(Finset.mem_filter.mp hv).2⟩

end Capacity.Paper62
