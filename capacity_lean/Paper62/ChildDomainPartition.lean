import Paper62.ProtectedDomainRestriction

/-! A finite disjoint family of child balls partitions the parent up to null
spheres when its open exterior is added as one extra region. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical
namespace Capacity.Paper62
variable {d : ℕ} {ι : Type*} [Fintype ι]

def childPartition (D : Set (Space d)) (b : ι → Space d) (r : ℝ) : Option ι → Set (Space d)
  | none => D \ (⋃ i, closedBall (b i) r)
  | some i => ball (b i) r

theorem child_partition_geometry (hd : 0<d) (D : Set (Space d)) (op : IsOpen D) (bounded : Bornology.IsBounded D)
    (b : ι → Space d) (r : ℝ) (inside : ∀ i, ball (b i) r⊆D)
    (disjoint : (univ : Set ι).PairwiseDisjoint (fun i => ball (b i) r)) :
    let C := childPartition D b r
    let V := ⋃ i∈(Finset.univ : Finset (Option ι)), C i
    (∀ i, IsOpen (C i)) ∧ (∀ i, Bornology.IsBounded (C i)) ∧ (univ : Set (Option ι)).PairwiseDisjoint C ∧
      V⊆D ∧ MeasurableSet (D \ V) ∧ volume (D \ V)=0 := by
  intro C V
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have opens (i : Option ι) : IsOpen (C i) := by
    cases i with
    | none => exact op.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
    | some i => exact isOpen_ball
  have sub (i : Option ι) : C i⊆D := by cases i with
    | none => exact sdiff_subset
    | some i => exact inside i
  have outer (i : ι) : Disjoint (C none) (C (some i)) := disjoint_left.mpr fun _ h hi =>
    h.2 (mem_iUnion.mpr ⟨i,ball_subset_closedBall hi⟩)
  have contains (i : Option ι) : C i⊆V := fun _ h => mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,h⟩
  refine ⟨opens,fun i => bounded.subset (sub i),?_,iUnion₂_subset (fun i _ => sub i),
    op.measurableSet.diff ((isOpen_iUnion fun i => isOpen_iUnion fun _ => opens i).measurableSet),?_⟩
  · intro i _ j _ ne
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact outer _
    · exact (outer _).symm
    · exact disjoint (mem_univ _) (mem_univ _) (fun h => ne (congrArg some h))
  · apply measure_mono_null (t:=⋃ i, sphere (b i) r) _ (measure_iUnion_null fun i => Measure.addHaar_sphere volume (b i) r)
    rintro x ⟨hx,out⟩
    have closed : x∈⋃ i, closedBall (b i) r := Classical.byContradiction fun neg => out (contains none ⟨hx,neg⟩)
    obtain ⟨i,hi⟩ := mem_iUnion.mp closed
    apply mem_iUnion.mpr
    exact ⟨i,le_antisymm (mem_closedBall.mp hi) (le_of_not_gt fun lt => out (contains (some i) (mem_ball.mpr lt)))⟩

end Capacity.Paper62

