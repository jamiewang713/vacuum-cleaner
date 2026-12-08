import Paper62.BrownianGreenPotential

/-! A heat-kernel test for the converse of the Brownian ball hitting
bound on page 15. Time integrals are nonnegative. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace Capacity.Paper62

def heatOccupation {d : ℕ} (z : Space d) (e : ℝ) (J : Set ℝ) (f : BrownianTrajectory d) : ℝ≥0∞ :=
  ∫⁻ t in J, ENNReal.ofReal (radialHeatKernel d e ‖z+f t.toNNReal‖)

theorem measurable_heatOccupation {d : ℕ} (e : ℝ) (J : Set ℝ) :
    Measurable (fun p : Space d × BrownianTrajectory d => heatOccupation p.1 e J p.2) := by
  have m : Measurable (fun p : (Space d × BrownianTrajectory d) × ℝ =>
      ENNReal.ofReal (radialHeatKernel d e ‖p.1.1+p.1.2 p.2.toNNReal‖)) := by
    unfold radialHeatKernel; fun_prop
  exact m.lintegral_prod_right' (ν:=volume.restrict J)

theorem heatOccupation_mean {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (br : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (z : Space d) {e : ℝ} (ep : 0<e) {J : Set ℝ} (mJ : MeasurableSet J) (pos : J⊆Ioi 0) :
    (∫⁻ f, heatOccupation z e J f ∂Q) = ∫⁻ t in J, ENNReal.ofReal (radialHeatKernel d (e+t) ‖z‖) := by
  let := br.gaussian.isProbabilityMeasure
  let K (t : ℝ) (f : BrownianTrajectory d) := radialHeatKernel d e ‖z+f t.toNNReal‖
  have mk : Measurable (fun p : BrownianTrajectory d × ℝ => ENNReal.ofReal (K p.2 p.1)) := by dsimp [K,radialHeatKernel]; fun_prop
  change (∫⁻ f, ∫⁻ t in J, ENNReal.ofReal (K t f) ∂volume ∂Q)=_
  rw [lintegral_lintegral_swap mk.aemeasurable]
  apply setLIntegral_congr_fun mJ
  intro t ht
  have tp := mem_Ioi.mp (pos ht)
  have int : Integrable (K t) Q := (integrable_const ((Real.sqrt e)⁻¹^d)).mono' (by
    have m : Measurable (K t) := by
      dsimp only [K,radialHeatKernel]
      exact measurable_const.mul (((measurable_const.add (measurable_trajectory_eval t.toNNReal)).norm.pow_const 2).neg.div_const _ |>.exp)
    exact m.aestronglyMeasurable) (by
    filter_upwards with f
    dsimp [K,radialHeatKernel]; rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun f => by dsimp [K,radialHeatKernel]; positivity)]
  apply congrArg ENNReal.ofReal
  simpa only [K,Real.coe_toNNReal t tp.le] using brownian_heat_step br z (Real.toNNReal_pos.mpr tp) ep

theorem heatOccupation_mean_le_green {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (br : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (z : Space d) {e : ℝ} (ep : 0<e) :
    (∫⁻ f, heatOccupation z e (Ioi 0) f ∂Q) ≤ radialGreen d ‖z‖ := by
  rw [heatOccupation_mean br z ep measurableSet_Ioi Subset.rfl]
  let k (t : ℝ) := ENNReal.ofReal (radialHeatKernel d t ‖z‖)
  calc
    _ = ∫⁻ t : ℝ, (Ioi e).indicator k (t+e) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr; intro t
      by_cases h : 0<t
      · rw [indicator_of_mem (mem_Ioi.mpr h),indicator_of_mem (show t+e∈Ioi e by change e<t+e; linarith)]
        simp only [k,add_comm t e]
      · rw [indicator_of_notMem (show t∉Ioi 0 from h),indicator_of_notMem (show t+e∉Ioi e by change ¬e<t+e; linarith)]
    _ = ∫⁻ t in Ioi e, k t := by rw [lintegral_add_right_eq_self,lintegral_indicator measurableSet_Ioi]
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set volume (Ioi_subset_Ioi ep.le)) le_rfl

end Capacity.Paper62
