import Paper62.BrownianTrajectory
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! Linear interpolation of a discrete path on the uniform mesh of [0,1]. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Capacity.Paper62

abbrev UnitTrajectory (d : ℕ) := C(unitInterval, Space d)

instance unitTrajectoryMeasurableSpace (d : ℕ) : MeasurableSpace (UnitTrajectory d) := borel _
instance unitTrajectoryBorelSpace (d : ℕ) : BorelSpace (UnitTrajectory d) := ⟨rfl⟩

def walkInterpolation {d : ℕ} (n : ℕ) (X : Path d) : UnitTrajectory d :=
  ⟨fun t => ∑ i ∈ Finset.range (n+1), (max 0 (1-|n*(t:ℝ)-i|)) • X i,
    continuous_finsetSum _ fun _ _ => by fun_prop⟩

def rescaledWalkInterpolation {d : ℕ} (n : ℕ) (X : Path d) : UnitTrajectory d :=
  walkInterpolation n (fun j => (Real.sqrt n)⁻¹ • X j)

theorem continuous_walkInterpolation {d : ℕ} (n : ℕ) : Continuous (walkInterpolation (d:=d) n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path d × unitInterval => ∑ i ∈ Finset.range (n+1), (max 0 (1-|n*(p.2:ℝ)-i|)) • p.1 i)
  apply continuous_finsetSum _; intro i _; fun_prop

theorem measurable_rescaledWalkInterpolation {d : ℕ} (n : ℕ) : Measurable (rescaledWalkInterpolation (d:=d) n) :=
  (continuous_walkInterpolation n).measurable.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply (X:=fun _ : ℕ => Space d) i).const_smul ((Real.sqrt n)⁻¹:ℝ))

theorem walkInterpolation_on_cell {d n k : ℕ} (X : Path d) (t : unitInterval) (inside : k<n)
    (left : (k:ℝ)≤n*(t:ℝ)) (right : n*(t:ℝ)≤k+1) :
    walkInterpolation n X t = (1-(n*(t:ℝ)-k)) • X k+(n*(t:ℝ)-k) • X (k+1) := by
  let w (i : ℕ) := max 0 (1-|n*(t:ℝ)-i|)
  have wk : w k=1-(n*(t:ℝ)-k) := by
    dsimp [w]; rw [abs_of_nonneg (sub_nonneg.mpr left),max_eq_right (by linarith)]
  have wk' : w (k+1)=n*(t:ℝ)-k := by
    dsimp [w]; push_cast; rw [abs_of_nonpos (sub_nonpos.mpr right),max_eq_right (by linarith)]; ring
  have off (i : ℕ) (lo : i≠k) (hi : i≠k+1) : w i=0 := by
    dsimp [w]; apply max_eq_left
    rcases lt_or_gt_of_ne lo with l | g
    · have lt : (i:ℝ)+1≤k := by exact_mod_cast l
      rw [abs_of_nonneg (by linarith)]; linarith
    · have lt : (k:ℝ)+2 ≤ i := by exact_mod_cast (show k+2 ≤ i by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
  have sub : ({k,k+1}:Finset ℕ) ⊆ Finset.range (n+1) := by intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi; rcases hi with rfl|rfl <;> simp <;> omega
  change (∑ i ∈ Finset.range (n+1), w i • X i) = _
  rw [← Finset.sum_subset sub (fun i _ out => by
    have ne : i≠k ∧ i≠k+1 := by simpa using out
    rw [off i ne.1 ne.2,zero_smul])]
  simp [wk,wk',Finset.sum_insert]

theorem exists_mesh_cell {n : ℕ} (pos : 0<n) (t : unitInterval) :
    ∃ k : ℕ, k<n ∧ (k:ℝ)≤n*(t:ℝ) ∧ n*(t:ℝ)≤k+1 := by
  let x := n*(t:ℝ)
  have xp : 0≤x := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have xn : x≤n := by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg n)
  by_cases top : x=(n:ℝ)
  · refine ⟨n-1,by omega,?_,?_⟩
    · change ((n-1:ℕ):ℝ)≤x
      rw [top]; exact Nat.cast_le.mpr (Nat.sub_le ..)
    · change x≤((n-1:ℕ):ℝ)+1
      rw [top,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]; linarith
  · have k := Nat.floor_lt (a:=x) (n:=n) xp |>.mpr (lt_of_le_of_ne xn top)
    exact ⟨⌊x⌋₊,k,Nat.floor_le xp,(Nat.lt_floor_add_one x).le⟩

/-- An endpoint error bound holds throughout the linearly interpolated path. -/
theorem walkInterpolation_distance {d n : ℕ} (n0 : 0<n) (X Y : Path d) {r : ℝ} (rp : 0≤r)
    (close : ∀ j≤n, dist (X j) (Y j)≤r) : dist (walkInterpolation n X) (walkInterpolation n Y)≤r := by
  apply (ContinuousMap.dist_le rp).mpr
  intro t
  obtain ⟨k,kn,lo,hi⟩ := exists_mesh_cell n0 t
  let u := n*(t:ℝ)-k
  have up : 0≤u := sub_nonneg.mpr lo
  have rest : 0≤1-u := by dsimp only [u]; linarith
  rw [walkInterpolation_on_cell X t kn lo hi,walkInterpolation_on_cell Y t kn lo hi,dist_eq_norm]
  change ‖((1-u) • X k+u • X (k+1))-((1-u) • Y k+u • Y (k+1))‖≤r
  rw [show ((1-u) • X k+u • X (k+1))-((1-u) • Y k+u • Y (k+1)) =
    (1-u) • (X k-Y k)+u • (X (k+1)-Y (k+1)) by simp only [smul_sub]; abel]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg up,abs_of_nonneg rest,← dist_eq_norm,← dist_eq_norm]
  linarith only [mul_le_mul_of_nonneg_left (close k kn.le) rest,mul_le_mul_of_nonneg_left (close (k+1) kn) up]

end Capacity.Paper62
