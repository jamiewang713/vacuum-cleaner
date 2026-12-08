import Paper62.EscapeEvents
import Paper62.ProtectedPlay
import Mathlib.Topology.Maps.Proper.Basic

/-! The prospective closed history through a shell of the current query,
and measurable tests of its distance to an endpoint. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

/-- The tested set after the finite history, in the manuscript's closed
protected region. -/
def completedSweep {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n) : Set (Space d) :=
  ⋃ i : Fin n, closure D ∩ closedBall (h i).center (h i).radius

def prospectiveSweep {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n) (c : Space d) (r : ℝ) :=
  completedSweep D h ∪ (closure D ∩ closedBall c r)

theorem completedSweep_eq_protectedHistory {d : ℕ} (D : Set (Space d)) (q : ℕ → ProtectedQuery d) (n : ℕ) :
    completedSweep D (fun i : Fin n => q i) = protectedHistory D q n := by
  ext w
  simp only [completedSweep,protectedHistory,ProtectedQuery.sweep,min_self,mem_iUnion,Finset.mem_range,exists_prop]
  exact ⟨fun ⟨i,hi⟩ => ⟨i,i.2,hi⟩,fun ⟨k,hk,hw⟩ => ⟨⟨k,hk⟩,hw⟩⟩

theorem unseenRegion_eq_diff_completedSweep {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n) :
    unseenRegion D h = D \ completedSweep D h := by
  ext w
  constructor
  · rintro ⟨hw,ht⟩
    refine ⟨hw,fun h => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ht i hi.2
  · rintro ⟨hw,ht⟩
    exact ⟨hw,fun i hi => ht (mem_iUnion.mpr ⟨i,subset_closure hw,hi⟩)⟩

theorem completedSweep_snoc {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n) (q : ProtectedQuery d) :
    completedSweep D (Fin.snoc h q) = prospectiveSweep D h q.center q.radius := by
  ext w
  simp [completedSweep,prospectiveSweep,Fin.exists_fin_succ',or_comm,and_or_left]

theorem isClosed_completedSweep {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n) :
    IsClosed (completedSweep D h) := isClosed_iUnion_of_finite fun _ => isClosed_closure.inter isClosed_closedBall

theorem isClosed_prospectiveSweep {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n) (c : Space d) (r : ℝ) :
    IsClosed (prospectiveSweep D h c r) := (isClosed_completedSweep D h).union (isClosed_closure.inter isClosed_closedBall)

private theorem measurableSet_near_clippedBall {d : ℕ} {X : Type*} [MeasurableSpace X] {K : Set (Space d)}
    (hK : IsCompact K) {c z : X → Space d} {r : X → ℝ} (mc : Measurable c) (mz : Measurable z)
    (mr : Measurable r) {b : ℝ} (hb : 0 ≤ b) :
    MeasurableSet {x | z x ∈ cthickening b (K ∩ closedBall (c x) (r x))} := by
  let P := Space d × Space d × ℝ
  let C := {p : P × K | dist (p.2 : Space d) p.1.1 ≤ p.1.2.2 ∧ dist p.1.2.1 (p.2 : Space d) ≤ b}
  have mC : IsClosed C := (isClosed_le ((continuous_subtype_val.comp continuous_snd).dist continuous_fst.fst)
    continuous_fst.snd.snd).inter (isClosed_le (continuous_fst.snd.fst.dist (continuous_subtype_val.comp continuous_snd)) continuous_const)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have m := (isClosedMap_fst_of_compactSpace C mC).measurableSet.preimage (mc.prodMk (mz.prodMk mr))
  convert m using 1
  ext x
  rw [mem_ofPred_eq,(hK.inter_right isClosed_closedBall).cthickening_eq_biUnion_closedBall hb]
  constructor
  · intro h
    obtain ⟨y,⟨hy,hc⟩,hz⟩ := mem_iUnion₂.mp h
    exact ⟨((c x,z x,r x),⟨y,hy⟩),⟨hc,hz⟩,rfl⟩
  · rintro ⟨⟨p,y⟩,hp,he⟩
    change p = (c x,z x,r x) at he
    subst p
    exact mem_iUnion₂.mpr ⟨y,⟨y.2,hp.1⟩,hp.2⟩

theorem measurableSet_near_completedSweep {d n : ℕ} {X : Type*} [MeasurableSpace X] {D : Set (Space d)}
    (hD : Bornology.IsBounded D) {h : X → QueryHistory d n} (mh : Measurable h) {z : X → Space d} (mz : Measurable z)
    {b : ℝ} (hb : 0 ≤ b) : MeasurableSet {x | z x ∈ cthickening b (completedSweep D (h x))} := by
  have eq (x : X) : z x ∈ cthickening b (completedSweep D (h x)) ↔
      ∃ i : Fin n, z x ∈ cthickening b (closure D ∩ closedBall (h x i).center (h x i).radius) := by
    rw [(isClosed_completedSweep D (h x)).cthickening_eq_biUnion_closedBall hb]
    simp_rw [(isClosed_closure.inter isClosed_closedBall).cthickening_eq_biUnion_closedBall hb]
    constructor
    · intro hw
      obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact ⟨i,mem_iUnion₂.mpr ⟨y,hi,hz⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp hi
      exact mem_iUnion₂.mpr ⟨y,mem_iUnion.mpr ⟨i,hy⟩,hz⟩
  simp_rw [eq,ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have mi := (measurable_pi_apply i).comp mh
  exact measurableSet_near_clippedBall hD.isCompact_closure (ProtectedQuery.measurable_center.comp mi) mz
    ((ProtectedQuery.measurable_radius.comp mi).coe_nnreal_real) hb

/-- Joint Borel measurability includes the uncompleted query radius,
which can in particular be the distance to a prospective marked point. -/
theorem measurableSet_near_prospectiveSweep {d n : ℕ} {X : Type*} [MeasurableSpace X] {D : Set (Space d)}
    (hD : Bornology.IsBounded D) {h : X → QueryHistory d n} (mh : Measurable h) {c z : X → Space d}
    {r : X → ℝ} (mc : Measurable c) (mz : Measurable z) (mr : Measurable r) {b : ℝ} (hb : 0 ≤ b) :
    MeasurableSet {x | z x ∈ cthickening b (prospectiveSweep D (h x) (c x) (r x))} := by
  simp only [prospectiveSweep,cthickening_union,mem_union,ofPred_or]
  exact (measurableSet_near_completedSweep hD mh mz hb).union (measurableSet_near_clippedBall hD.isCompact_closure mc mz mr hb)

end Capacity.Paper62
