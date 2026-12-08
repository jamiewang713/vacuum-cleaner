import Paper62.WalkInterpolation
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniform convergence of linear interpolation for each continuous path
on the compact time interval. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace Capacity.Paper62

def meshTime (n j : ℕ) : unitInterval :=
  ⟨min 1 ((j:ℝ)/n),le_min zero_le_one (by positivity),min_le_left ..⟩

theorem meshTime_val {n j : ℕ} (n0 : 0<n) (jn : j≤n) : (meshTime n j : ℝ)=(j:ℝ)/n :=
  min_eq_right ((div_le_one (Nat.cast_pos.mpr n0)).mpr (Nat.cast_le.mpr jn))

def interpolateUnitPath {d : ℕ} (n : ℕ) (f : UnitTrajectory d) : UnitTrajectory d :=
  walkInterpolation n fun j => f (meshTime n j)

theorem continuous_interpolateUnitPath {d : ℕ} (n : ℕ) : Continuous (interpolateUnitPath (d:=d) n) :=
  (continuous_walkInterpolation n).comp (continuous_pi fun j => continuous_eval_const (meshTime n j))

theorem interpolateUnitPath_tendsto {d : ℕ} (f : UnitTrajectory d) :
    Tendsto (fun n => interpolateUnitPath n f) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro e ep
  obtain ⟨δ,dp,uniform⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) (e/2) (half_pos ep)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually (gt_mem_nhds dp),eventually_ge_atTop 1] with n small n0
  apply lt_of_le_of_lt _ (half_lt_self ep)
  apply (ContinuousMap.dist_le (half_pos ep).le).mpr
  intro t
  obtain ⟨k,kn,lo,hi⟩ := exists_mesh_cell n0 t
  let u := n*(t:ℝ)-k
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr n0
  have up : 0≤u := sub_nonneg.mpr lo
  have rest : 0≤1-u := by dsimp only [u]; linarith only [hi]
  have close (j : ℕ) (jn : j≤n) (near : |(j:ℝ)-n*(t:ℝ)|≤1) : dist (f (meshTime n j)) (f t)≤e/2 := by
    apply (uniform ?_).le
    change |(meshTime n j:ℝ)-(t:ℝ)|<δ
    rw [meshTime_val n0 jn,div_sub' np.ne',abs_div,abs_of_pos np]
    exact ((div_le_div_iff_of_pos_right np).mpr near).trans_lt small
  have left := close k kn.le (abs_le.mpr ⟨by linarith only [hi],by linarith only [lo]⟩)
  have right := close (k+1) kn (by push_cast; exact abs_le.mpr ⟨by linarith only [hi],by linarith only [lo]⟩)
  change dist (walkInterpolation n (fun j => f (meshTime n j)) t) (f t)≤_
  rw [walkInterpolation_on_cell _ t kn lo hi]
  exact (convex_closedBall (f t) (e/2)) (mem_closedBall.mpr left) (mem_closedBall.mpr right) rest up (sub_add_cancel 1 u)

end Capacity.Paper62
