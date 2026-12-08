import Paper62.RetainedCellVolume
import Capacity.OpportunityLocality

/-! The half-open cube mesh and the fine-grid representatives on page 20. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Paper62

def bufferedCubeCenter {d : ℕ} (ℓ : ℝ) (k : GridIndex d) : Space d :=
  WithLp.toLp 2 (fun i => (k i:ℝ)*(ℓ/(100*Real.sqrt d)))

def bufferedCube {d : ℕ} (ℓ : ℝ) (k : GridIndex d) : Set (Space d) :=
  {w | ∀ i, w i/(ℓ/(100*Real.sqrt d)) ∈ Ico ((k i:ℝ)-1/2) ((k i:ℝ)+1/2)}

def bufferedCubeIndex {d : ℕ} (ℓ : ℝ) (w : Space d) : GridIndex d := fun i => round (w i/(ℓ/(100*Real.sqrt d)))

theorem mem_bufferedCube {d : ℕ} (ℓ : ℝ) (k : GridIndex d) (w : Space d) :
    w ∈ bufferedCube ℓ k ↔ bufferedCubeIndex ℓ w=k := by
  change (∀ i, _ ∈ Ico _ _) ↔ _=_
  simp only [← round_eq_iff,funext_iff,bufferedCubeIndex]

theorem bufferedCube_geometry {d : ℕ} (hd : 0 < d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ k : GridIndex d, MeasurableSet (bufferedCube ℓ k)) ∧
    (∀ k j : GridIndex d, k ≠ j → Disjoint (bufferedCube ℓ k) (bufferedCube ℓ j)) ∧
    ∀ k : GridIndex d, bufferedCube ℓ k ⊆ ball (bufferedCubeCenter ℓ k) (ℓ/100) := by
  let h := ℓ/(100*Real.sqrt d)
  have ds : 0 < Real.sqrt (d:ℝ) := by positivity
  have hp : 0 < h := by dsimp only [h]; positivity
  refine ⟨?_,?_,?_⟩
  · intro k; unfold bufferedCube; simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)
  · intro k j ne; apply Set.disjoint_left.mpr
    intro w hk hj
    exact ne (((mem_bufferedCube ℓ k w).mp hk).symm.trans ((mem_bufferedCube ℓ j w).mp hj))
  · intro k w hw
    have coord (i : Fin d) : |w i-bufferedCubeCenter ℓ k i| ≤ h/2 := by
      have entry := hw i
      change w i/h ∈ Ico ((k i:ℝ)-1/2) ((k i:ℝ)+1/2) at entry
      change |w i-(k i:ℝ)*h| ≤ _
      exact abs_le.mpr ⟨by linarith only [(le_div_iff₀ hp).mp entry.1],by linarith only [(div_lt_iff₀ hp).mp entry.2]⟩
    apply (dist_le_sqrt_dim_mul_of_coordinates (by positivity) coord).trans_lt
    change Real.sqrt d*(ℓ/(100*Real.sqrt d)/2) < ℓ/100
    field_simp
    linarith only [mul_pos hℓ ds]

def retainedCubeIndices {d : ℕ} (x : Space d) (r ℓ : ℝ) (A : Set (Space d)) : Finset (GridIndex d) :=
  let h := ℓ/(100*Real.sqrt d)
  (Finset.Icc (fun i => ⌈(x i-1.7*r)/h⌉) (fun i => ⌊(x i+1.7*r)/h⌋)).filter fun k =>
    bufferedCubeCenter ℓ k ∈ ball x (1.7*r) ∧ infDist (bufferedCubeCenter ℓ k) A ∈ Icc (0.9*ℓ) (1.1*ℓ)

theorem mem_retainedCubeIndices {d : ℕ} (hd : 0 < d) (x : Space d) (r : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (A : Set (Space d)) (k : GridIndex d) :
    k ∈ retainedCubeIndices x r ℓ A ↔
      bufferedCubeCenter ℓ k ∈ ball x (1.7*r) ∧ infDist (bufferedCubeCenter ℓ k) A ∈ Icc (0.9*ℓ) (1.1*ℓ) := by
  rw [retainedCubeIndices,Finset.mem_filter,and_iff_right_iff_imp]
  rintro ⟨atCenter,_⟩
  let h := ℓ/(100*Real.sqrt d)
  have hp : 0 < h := by dsimp [h]; positivity
  have near (i : Fin d) : |(k i:ℝ)*h-x i| < 1.7*r := (PiLp.dist_apply_le (p:=2) (bufferedCubeCenter ℓ k) x i).trans_lt atCenter
  apply Finset.mem_Icc.mpr; constructor
  · intro i; apply Int.ceil_le.mpr; apply (div_le_iff₀ hp).mpr; linarith only [(abs_lt.mp (near i)).1]
  · intro i; apply Int.le_floor.mpr; apply (le_div_iff₀ hp).mpr; linarith only [(abs_lt.mp (near i)).2]

theorem fine_grid_representative {d : ℕ} (hd : 0 < d) (f : Space d) :
    dist (capacityGridPoint (fun i => round (f i*(2*Real.sqrt d)))) f ≤ 1/4 := by
  let h := 2*Real.sqrt (d:ℝ)
  have hp : 0 < h := by dsimp [h]; positivity
  have coord (i : Fin d) : |capacityGridPoint (fun j => round (f j*(2*Real.sqrt d))) i-f i| ≤ (1/2)/h := by
    change |(round (f i*h):ℝ)/h-f i| ≤ _
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp,abs_sub_comm,mul_comm h (f i)]
    exact div_le_div_of_nonneg_right (abs_sub_round _) hp.le
  apply (dist_le_sqrt_dim_mul_of_coordinates (by positivity) coord).trans_eq
  dsimp only [h]
  field_simp
  norm_num

theorem fine_grid_nearest {d : ℕ} (hd : 0 < d) (f : Space d) (k : GridIndex d) :
    dist (capacityGridPoint (fun i => round (f i*(2*Real.sqrt d)))) f ≤ dist (capacityGridPoint k) f := by
  let h := 2*Real.sqrt (d:ℝ)
  have hp : 0 < h := by dsimp [h]; positivity
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2]
  apply Finset.sum_le_sum; intro i _
  apply pow_le_pow_left₀ dist_nonneg _ 2
  simp only [Real.dist_eq]
  change |(round (f i*h):ℝ)/h-f i| ≤ |(k i:ℝ)/h-f i|
  rw [div_sub' hp.ne',div_sub' hp.ne',abs_div,abs_div,mul_comm h (f i),abs_sub_comm (round _ : ℝ),abs_sub_comm (k i:ℝ)]
  exact div_le_div_of_nonneg_right (round_le _ _) (abs_nonneg _)

theorem retained_cube_representatives {d : ℕ} (hd : 0 < d) (x : Space d) (r : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {A : Set (Space d)} (closed : IsClosed A) :
    ∃ (foot : GridIndex d → Space d) (anchor : GridIndex d → GridIndex d), ∀ k ∈ retainedCubeIndices x r ℓ A,
      foot k ∈ A ∧ dist (bufferedCubeCenter ℓ k) (foot k)=infDist (bufferedCubeCenter ℓ k) A ∧
      dist (capacityGridPoint (anchor k)) (foot k) ≤ 1/4 ∧
      ∀ j : GridIndex d, dist (capacityGridPoint (anchor k)) (foot k) ≤ dist (capacityGridPoint j) (foot k) := by
  classical
  by_cases nonempty : A.Nonempty
  · choose foot member near using fun k : GridIndex d => closed.exists_infDist_eq_dist nonempty (bufferedCubeCenter ℓ k)
    exact ⟨foot,fun k i => round (foot k i*(2*Real.sqrt d)),fun k _ => ⟨member k,(near k).symm,fine_grid_representative hd _,fine_grid_nearest hd _⟩⟩
  · refine ⟨fun _ => 0,fun _ => 0,?_⟩
    intro k hk
    have lo := ((mem_retainedCubeIndices hd x r hℓ A k).mp hk).2.1
    rw [Set.not_nonempty_iff_eq_empty.mp nonempty,infDist_empty] at lo
    linarith

end Capacity.Paper62
