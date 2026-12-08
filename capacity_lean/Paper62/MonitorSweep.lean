import Paper62.RegionalDiscoveryBound
import Capacity.MarkedRadialThreshold
import Mathlib.Topology.Order.Compact

/-! Joint first crossings for a finite family tested during a clipped radial sweep. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity.Paper62
variable {d : ℕ}

/-- Inside a monitor with unit clearance, clipping a new query to the
protected region does not change the portion of its thickening seen there. -/
theorem monitor_clipped_thickening (F D Q : Set (Space d)) (c : Space d)
    {r : ℝ} (hr : 0 ≤ r) (clear : ∀ x ∈ Q, closedBall x 1 ⊆ closure D) :
    cthickening 1 (F ∪ (closure D ∩ closedBall c r)) ∩ Q =
      (cthickening 1 F ∪ closedBall c (1+r)) ∩ Q := by
  rw [cthickening_union]
  ext x
  constructor
  · rintro ⟨hf|hn,hq⟩
    · exact ⟨Or.inl hf,hq⟩
    · have h := cthickening_subset_of_subset 1 inter_subset_right hn
      rw [cthickening_closedBall (by norm_num) hr] at h
      exact ⟨Or.inr h,hq⟩
  · rintro ⟨hf|hn,hq⟩
    · exact ⟨Or.inl hf,hq⟩
    · obtain ⟨y,hxy,hyc⟩ := exists_dist_le_le (x := x) (z := c) (δ := 1) (ε := r)
        (by norm_num) hr (by linarith [mem_closedBall.mp hn])
      have hc : y ∈ closure D := clear x hq (mem_closedBall.mpr (dist_comm x y ▸ hxy))
      exact ⟨Or.inr (mem_cthickening_of_dist_le x y 1 _ ⟨hc,mem_closedBall.mpr hyc⟩ hxy),hq⟩

/-- Continuity all the way to each endpoint of one protected radial sweep. -/
theorem continuous_monitor_volume (hd : 0 < d) (D F : Set (Space d)) (c z : Space d) (ρ : ℝ)
    (clear : ∀ x ∈ ball z ρ, closedBall x 1 ⊆ closure D) :
    Continuous (fun t : ℝ => volume.real (cthickening 1 (F ∪ (closure D ∩ closedBall c (max t 0))) ∩ ball z ρ)) := by
  let P := cthickening 1 F
  let Q := ball z ρ
  have inc (t : ℝ) :
      volume.real (cthickening 1 (F ∪ (closure D ∩ closedBall c (max t 0))) ∩ Q) =
        volume.real (P ∩ Q) + volume.real (ball c (1+max t 0) ∩ (Q \ P)) := by
    rw [monitor_clipped_thickening _ _ _ _ (le_max_right _ _) clear]
    have pieces : (P ∪ closedBall c (1+max t 0)) ∩ Q =
        (P ∩ Q) ∪ (closedBall c (1+max t 0) ∩ (Q \ P)) := by ext; simp only [mem_inter_iff,mem_union,mem_sdiff]; tauto
    change volume.real ((P ∪ closedBall c (1+max t 0)) ∩ Q) = _
    have disj : Disjoint (P ∩ Q) (closedBall c (1+max t 0) ∩ (Q \ P)) :=
      disjoint_left.mpr fun _ h h' => h'.2.2 h.1
    have mset : MeasurableSet (closedBall c (1+max t 0) ∩ (Q \ P)) :=
      measurableSet_closedBall.inter (measurableSet_ball.diff isClosed_cthickening.measurableSet)
    have fin₁ : volume (P ∩ Q) ≠ ∞ := ((isBounded_ball (x := z) (r := ρ)).subset inter_subset_right).measure_lt_top.ne
    have fin₂ : volume (ball c (1+max t 0) ∩ (Q \ P)) ≠ ∞ := (isBounded_ball.subset inter_subset_left).measure_lt_top.ne
    rw [pieces,Measure.real,measure_union disj mset,marked_closedBall_volume_eq_ball hd,ENNReal.toReal_add fin₁ fin₂]
    rfl
  change Continuous (fun t : ℝ => volume.real (cthickening 1 (F ∪ (closure D ∩ closedBall c (max t 0))) ∩ Q))
  simp_rw [inc]
  exact continuous_const.add ((continuous_marked_ball_volume_toReal hd c
    (measurableSet_ball.diff isClosed_cthickening.measurableSet)).comp
    (continuous_const.add (continuous_id.max continuous_const)))

namespace ProtectedPolicy
variable {E ι : Type*} [MeasurableSpace E] {D : Set (Space d)}

/-- Stop one query at the first threshold in either monitor family, or at its
endpoint. Every earlier radius is strictly below all thresholds. At the
common stop the current discovery can contribute at most one to each test. -/
theorem first_monitor_radius (hd : 0 < d) (π : ProtectedPolicy d D E) (e : E)
    (q : Configuration d) (n : ℕ) (I : Finset ι) (z : ι → Space d) (ρ H : ι → ℝ)
    (clear : ∀ i ∈ I, ∀ x ∈ ball (z i) (ρ i), closedBall x 1 ⊆ closure D) :
    let tr := π.queryTrace e q
    let L : ℝ := (tr n).radius
    let V := fun i t => volume.real (cthickening 1 (π.partialHistory e q n t) ∩ ball (z i) (ρ i))
    let M := fun i t => V i t + π.partialCount e q n t (ball (z i) (ρ i))
    (∀ i ∈ I, V i 0 + protectedCount tr n (ball (z i) (ρ i)) ≤ H i) →
    ∃ l ∈ Icc 0 L, (∀ t ∈ Ico 0 l, ∀ i ∈ I, M i t < H i) ∧
      (∀ i ∈ I, M i l ≤ H i+1) ∧ (l = L ∨ ∃ i ∈ I, H i ≤ M i l) := by
  intro tr L V M start
  let f (i : ι) (t : ℝ) := V i (max t 0) + protectedCount tr n (ball (z i) (ρ i))
  have cont (i) (hi : i ∈ I) : Continuous (f i) :=
    (continuous_monitor_volume hd D (completedSweep D (π.history e q n)) (tr n).center (z i) (ρ i) (clear i hi)).add continuous_const
  let hit := Icc 0 L ∩ (({L} : Set ℝ) ∪ ⋃ i ∈ I, {t | H i ≤ f i t})
  have comp : IsCompact hit := isCompact_Icc.inter_right
    (isClosed_singleton.union (I.finite_toSet.isClosed_biUnion (fun i hi => isClosed_le continuous_const (cont i hi))))
  have hL : L ∈ hit := ⟨⟨(tr n).radius.coe_nonneg,le_rfl⟩,Or.inl rfl⟩
  obtain ⟨l,hl⟩ := comp.exists_isLeast ⟨L,hL⟩
  have range := hl.1.1
  have before (t) (ht : t ∈ Ico 0 l) (i) (hi : i ∈ I) : f i t < H i := by
    by_contra! h
    exact ht.2.not_ge (hl.2 ⟨⟨ht.1,ht.2.le.trans range.2⟩,Or.inr (mem_iUnion₂.mpr ⟨i,hi,h⟩)⟩)
  have interior (i) (t : ℝ) (ht : 0 ≤ t) (hne : t ≠ L) : M i t = f i t := by
    simp [M,f,partialCount,tr,L] at hne ⊢
    simp [hne,max_eq_left ht]
  refine ⟨l,range,fun t ht i hi => (interior i t ht.1 (ht.2.trans_le range.2).ne) ▸ before t ht i hi,?_,?_⟩
  · intro i hi
    have edge : f i l ≤ H i := by
      rcases range.1.eq_or_lt with he|hp
      · simpa only [← he,f,max_self] using start i hi
      · apply le_on_closure (fun t (ht : t ∈ Ico 0 l) => (before t ht i hi).le) (cont i hi).continuousOn continuousOn_const
        rw [closure_Ico hp.ne]
        exact ⟨range.1,le_rfl⟩
    by_cases he : l = L
    · have count := protectedCount_succ_le tr (ball (z i) (ρ i)) n
      have inc : (protectedCount tr (n+1) (ball (z i) (ρ i)):ℝ) ≤ protectedCount tr n (ball (z i) (ρ i))+1 := by exact_mod_cast count
      change V i l + (protectedCount tr (if l = L then n+1 else n) _:ℝ) ≤ _
      simp only [if_pos he]
      dsimp only [f] at edge
      rw [max_eq_left range.1] at edge
      linarith
    · rw [interior i l range.1 he]
      linarith
  · rcases hl.1.2 with he|hitI
    · exact Or.inl he
    · by_cases he : l = L
      · exact Or.inl he
      · obtain ⟨i,hi,reached⟩ := mem_iUnion₂.mp hitI
        exact Or.inr ⟨i,hi,(interior i l range.1 he) ▸ reached⟩

end ProtectedPolicy
end Capacity.Paper62
