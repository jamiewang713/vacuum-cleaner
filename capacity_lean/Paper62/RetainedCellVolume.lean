import Paper62.BufferedCutIntegration
import Capacity.UniformBallVolume

/-! Total volume of the retained cells that charge a single fine-grid point. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Paper62

theorem retained_cell_volume {d : ℕ} (hd : 0 < d) {ι : Type*} (Y : Finset ι) (cell : ι → Set (Space d))
    (center foot : ι → Space d) (anchor : ι → GridIndex d) {ℓ r : ℝ} (x : Space d) (A : Set (Space d))
    (scale : 1 ≤ ℓ) (separation : 1.7*r+2*ℓ ≤ 2*r) (mc : ∀ y ∈ Y, MeasurableSet (cell y))
    (disjoint : (Y : Set ι).PairwiseDisjoint cell)
    (retained : ∀ y ∈ Y, center y ∈ ball x (1.7*r) ∧ cell y ⊆ ball (center y) (ℓ/100) ∧
      foot y ∈ A ∧ dist (center y) (foot y) ≤ 1.1*ℓ ∧ dist (capacityGridPoint (anchor y)) (foot y) ≤ 1/4) :
    (∀ y ∈ Y, anchor y ∈ capacityGrid x r ∧ capacityGridPoint (anchor y) ∈ cthickening 1 A) ∧
    ∀ k ∈ capacityGrid x r, (∑ y ∈ Y with anchor y=k, volume (cell y)) ≤ ENNReal.ofReal (128*(2*ℓ)^d) := by
  classical
  have near y (hy : y ∈ Y) : dist (center y) (capacityGridPoint (anchor y)) ≤ 1.1*ℓ+1/4 := by
    obtain ⟨_,_,_,radius,mesh⟩ := retained y hy
    have tri := dist_triangle (center y) (foot y) (capacityGridPoint (anchor y))
    rw [dist_comm (foot y) _] at tri
    linarith only [tri,radius,mesh]
  constructor
  · intro y hy
    obtain ⟨atCenter,_,inA,_,mesh⟩ := retained y hy
    refine ⟨(mem_capacityGrid hd ..).mpr (mem_ball.mpr ?_),mem_cthickening_of_dist_le _ _ _ _ inA (by linarith only [mesh])⟩
    have tri := dist_triangle (capacityGridPoint (anchor y)) (center y) x
    rw [dist_comm (capacityGridPoint _) (center y)] at tri
    linarith only [tri,mem_ball.mp atCenter,near y hy,separation,scale]
  · intro k _
    let F := Y.filter (fun y => anchor y=k)
    have sub : ⋃ y ∈ F, cell y ⊆ ball (capacityGridPoint k) (2*ℓ) := by
      rintro w hw
      obtain ⟨y,hy,hw⟩ := mem_iUnion₂.mp hw
      obtain ⟨hy,eq⟩ := Finset.mem_filter.mp hy
      have hn := near y hy
      rw [eq] at hn
      have tri := dist_triangle w (center y) (capacityGridPoint k)
      exact mem_ball.mpr (by linarith only [tri,mem_ball.mp ((retained y hy).2.1 hw),hn,scale])
    have pair : (F : Set ι).PairwiseDisjoint cell := fun _ hi _ hj hne => disjoint (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hne
    have eq := measure_biUnion_finset (μ:=volume) pair (fun y hy => mc y (Finset.mem_filter.mp hy).1)
    exact eq.symm.le.trans ((measure_mono sub).trans (volume_ball_le_uniform hd _ (by linarith)))

end Capacity.Paper62
