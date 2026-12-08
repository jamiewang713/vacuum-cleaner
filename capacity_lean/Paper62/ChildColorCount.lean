import Paper62.ParentChildMesh
import Paper62.ChildCoreVisits
import Paper62.ChildCoreOccupancy

/-! Counting exceptional cores by residue classes, and their visits by original
atoms plus a possible initial center. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical
namespace Capacity.Paper62
variable {d : ℕ}

/-- If no k distinct marked indices have one color, each fiber contributes
at most k to the count, including for an empty mesh. -/
theorem colored_child_count {ι χ : Type*} [Fintype χ] (G : Finset ι) (color : ι → χ) (k : ℕ) (bad : ι → Prop)
    (exclude : ∀ S∈G.powersetCard k, (∀ i∈S, bad i) → (∀ i∈S, ∀ j∈S, color i=color j) → False) :
    (G.filter bad).card≤Fintype.card χ*k := by
  let F := G.filter bad
  have counts (x : χ) : (F.filter fun i => color i=x).card≤k := by
    by_contra! many
    obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq many.le
    have info (i : ι) (hi : i∈S) := Finset.mem_filter.mp (sub hi)
    exact exclude S (Finset.mem_powersetCard.mpr ⟨fun i hi => (Finset.mem_filter.mp (info i hi).1).1,card⟩)
      (fun i hi => (Finset.mem_filter.mp (info i hi).1).2)
      (fun i hi j hj => (info i hi).2.trans (info j hj).2.symm)
  change F.card≤_
  rw [Finset.card_eq_sum_card_fiberwise (f:=color) (t:=Finset.univ) (fun i _ => Finset.mem_univ (color i))]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => counts i)).trans_eq (by simp)

/-- The two residue periods give disjoint enlarged regions and separated trial
cores respectively. -/
theorem child_mesh_colors (hd : 0<d) {r R : ℝ} (rp : 0<r) (lp : 0<Real.log R) :
    let c := ⌈800*Real.sqrt d⌉₊
    let s := ⌈100*Real.sqrt d*(Real.log R)^2⌉₊
    ∀ (i j : GridIndex d), i≠j →
      ((∀ t, (i t : ZMod c)=(j t : ZMod c)) → Disjoint (ball (bufferedCubeCenter r i) (4*r)) (ball (bufferedCubeCenter r j) (4*r))) ∧
      ((∀ t, (i t : ZMod s)=(j t : ZMod s)) → r*(Real.log R)^2≤dist (bufferedCubeCenter r i) (bufferedCubeCenter r j)) := by
  intro c s i j ne
  have root : 0<Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let _ : NeZero c := ⟨(Nat.ceil_pos.mpr (by positivity : 0<800*Real.sqrt (d:ℝ))).ne'⟩
  let _ : NeZero s := ⟨(Nat.ceil_pos.mpr (by positivity : 0<100*Real.sqrt (d:ℝ)*(Real.log R)^2)).ne'⟩
  have den : 0<100*Real.sqrt (d:ℝ) := by positivity
  have h := div_nonneg rp.le den.le
  constructor
  · intro col
    have sep := (child_mesh_color_separation hd rp c).2 i j ne col
    have period := mul_le_mul_of_nonneg_right (Nat.le_ceil (800*Real.sqrt (d:ℝ))) h
    change 800*Real.sqrt (d:ℝ)*(r/(100*Real.sqrt d))≤(c:ℝ)*_ at period
    have id : 800*Real.sqrt (d:ℝ)*(r/(100*Real.sqrt d))=8*r := by field_simp; ring
    exact Metric.ball_disjoint_ball (by linarith only [period,sep,id])
  · intro col
    apply le_trans _ ((child_mesh_color_separation hd rp s).2 i j ne col)
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (100*Real.sqrt (d:ℝ)*(Real.log R)^2)) h)
    apply le_of_eq; field_simp

theorem ProtectedPolicy.visits_to_marked_children {ι E : Type*} [MeasurableSpace E] {D : Set (Space d)}
    (π : ProtectedPolicy d D E) (e : E) (cfg : Configuration d) (b : ι → Space d) (r : ℝ)
    (S : Finset ι) (inside : ∀ i∈S, ball (b i) r⊆D)
    (M u N : ℕ) (occupancy : ∀ i∈S, configurationCount (childCoreWindow (b i) r) cfg≤M) :
    ((Finset.range N).filter fun j => ∃ i∈S, (π.queryTrace e cfg (u+j)).center∈ball (b i) r).card≤S.card*(M+1) := by
  let V (i : ι) := (Finset.range N).filter fun j => (π.queryTrace e cfg (u+j)).center∈ball (b i) r
  have one (i : ι) (hi : i∈S) : (V i).card≤M+1 := by
    have test := π.finite_core_visit_count e cfg (childCoreWindow (b i) r) (inside i hi)
      ((Finset.range N).map (addLeftEmbedding u))
    rw [Finset.filter_map,Finset.card_map] at test
    exact test.trans (Nat.add_le_add_right (occupancy i hi) 1)
  apply (Finset.card_le_card (t:=S.biUnion V) ?_).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum one).trans_eq (by simp)))
  intro j hj
  obtain ⟨range,i,hi,mem⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨range,mem⟩⟩

end Capacity.Paper62

