import Paper62.HeatOccupationAtHit
import Paper62.BrownianRemoteReturn

/-! Removing the heat regularization recovers the lower Newtonian
hitting probability from any point outside a positive-radius ball. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal Topology
namespace Capacity.Paper62

private theorem heat_boundary_error_vanishes (d : ℕ) {r : ℝ} (rp : 0<r) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (radialHeatKernel d ((n:ℝ)+1)⁻¹ r)*ENNReal.ofReal ((n:ℝ)+1))
      atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) tendsto_natCast_atTop_atTop
  have vanish := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1/2:ℝ)*d+1) (r^2/2) (by positivity)).comp grow
  have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp vanish
  simp only [ENNReal.ofReal_zero] at lim
  apply lim.congr'
  filter_upwards with n
  let x := (n:ℝ)+1
  have xp : 0<x := by dsimp only [x]; positivity
  change ENNReal.ofReal (x^((1/2:ℝ)*d+1)*Real.exp (-(r^2/2)*x))=ENNReal.ofReal (radialHeatKernel d x⁻¹ r)*ENNReal.ofReal x
  rw [← ENNReal.ofReal_mul (by dsimp [radialHeatKernel]; positivity),radialHeatKernel,Real.sqrt_inv,inv_inv,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast xp.le,Real.rpow_add xp,Real.rpow_one,show -r^2/(2*x⁻¹)=-(r^2/2)*x by field_simp]
  congr 1; ring

theorem canonical_closed_ball_hit_lower {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (br : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) (hd : 3≤d)
    (z : Space d) {r : ℝ} (rp : 0<r) (outside : r<‖z‖) :
    ENNReal.ofReal ((r/‖z‖)^(d-2)) ≤ Q {f | ∃ s : ℝ≥0, ‖z+f s‖≤r} := by
  let H (n : ℕ) : ℝ := n+1
  let e (n : ℕ) := (H n)⁻¹
  let U (n : ℕ) (t : ℝ) := (Ioo 0 (H n)).indicator (fun t => ENNReal.ofReal (radialHeatKernel d (e n+t) ‖z‖)) t
  let u (t : ℝ) := (Ioi (0:ℝ)).indicator (fun t => ENNReal.ofReal (radialHeatKernel d t ‖z‖)) t
  let hit := Q {f | ∃ s : ℝ≥0, ‖z+f s‖≤r}
  have grow : Tendsto H atTop atTop := tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) tendsto_natCast_atTop_atTop
  have ep (n : ℕ) : 0<e n := by dsimp only [e,H]; positivity
  have lim : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp grow
  have conv (t : ℝ) : Tendsto (fun n => U n t) atTop (𝓝 (u t)) := by
    by_cases tp : 0<t
    · have ct : ContinuousAt (fun v : ℝ => ENNReal.ofReal (radialHeatKernel d v ‖z‖)) t := by
        apply ENNReal.continuous_ofReal.continuousAt.comp (f:=fun v => radialHeatKernel d v ‖z‖)
        unfold radialHeatKernel
        fun_prop (disch:=positivity)
      have seq : Tendsto (fun n => e n+t) atTop (𝓝 t) := by simpa using lim.add_const t
      dsimp only [u]; rw [indicator_of_mem (mem_Ioi.mpr tp)]
      apply (ct.tendsto.comp seq).congr'
      filter_upwards [grow.eventually_gt_atTop t] with n hn
      simp only [Function.comp_apply,U,indicator_of_mem (show t∈Ioo 0 (H n) from ⟨tp,hn⟩)]
    · dsimp only [u]; rw [indicator_of_notMem (show t∉Ioi 0 from tp)]
      exact tendsto_const_nhds.congr' (.of_forall fun n => (indicator_of_notMem (show t∉Ioo 0 (H n) from fun h => tp h.1) _).symm)
  have meas (n : ℕ) : Measurable (U n) := by apply Measurable.indicator _ measurableSet_Ioo; dsimp [radialHeatKernel]; fun_prop
  have fatou := lintegral_liminf_le (μ:=volume) (u:=atTop) meas
  have id (t) := (conv t).liminf_eq
  simp_rw [id] at fatou
  have each (n : ℕ) : (∫⁻ t, U n t)≤ENNReal.ofReal (radialHeatKernel d (e n) r)*ENNReal.ofReal (H n)+radialGreen d r*hit := by
    dsimp only [U]; rw [lintegral_indicator measurableSet_Ioo]
    exact finite_heat_before_ball_hit br z rp outside (ep n) ⟨H n,by dsimp [H]; positivity⟩
  have zero := (heat_boundary_error_vanishes d rp).add_const (radialGreen d r*hit)
  rw [zero_add] at zero
  have bound := fatou.trans ((liminf_le_liminf (Eventually.of_forall each)).trans_eq zero.liminf_eq)
  change (∫⁻ t, (Ioi (0:ℝ)).indicator _ t)≤_ at bound
  rw [lintegral_indicator measurableSet_Ioi] at bound
  change radialGreen d ‖z‖≤radialGreen d r*hit at bound
  have nonzero : radialGreen d r≠0 := by
    rw [radialGreen_eq hd rp,ne_eq,ENNReal.ofReal_eq_zero,not_le]
    have dr : (3:ℝ)≤d := by exact_mod_cast hd
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  have finite : radialGreen d r≠∞ := by rw [radialGreen_eq hd rp]; exact ENNReal.ofReal_ne_top
  rw [radialGreen_ratio hd rp (rp.trans outside),mul_comm (radialGreen d r) hit] at bound
  exact (ENNReal.mul_le_mul_iff_left nonzero finite).mp bound

end Capacity.Paper62
