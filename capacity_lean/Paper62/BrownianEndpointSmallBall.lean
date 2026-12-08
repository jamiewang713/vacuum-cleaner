import Paper62.BrownianHeatKernel

/-! The Gaussian endpoint estimate used to propagate H1 on p. 19. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity.Paper62

/-- Test the endpoint against a Gaussian of width r. The heat convolution
gives a dimension-uniform small-ball prefactor. -/
theorem brownian_endpoint_small_ball {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) {s : ℝ≥0} (hs : 0 < s)
    {r : ℝ} (hr : 0 < r) :
    P {w | ‖B s w‖ ≤ r} ≤ ENNReal.ofReal (Real.exp (1/2)*(r/Real.sqrt s)^d) := by
  let := hB.gaussian.isProbabilityMeasure
  let f (w : Ω) := radialHeatKernel d (r^2) ‖B s w‖
  let C := r⁻¹^d*Real.exp (-(1/2))
  have cp : 0 < C := by dsimp [C]; positivity
  have form (w : Ω) : f w = r⁻¹^d*Real.exp (-‖B s w‖^2/(2*r^2)) := by
    simp only [f,radialHeatKernel,Real.sqrt_sq hr.le]
  have mB := hB.measurable s
  have hi : Integrable f P := (integrable_const (r⁻¹^d)).mono' (by dsimp [f,radialHeatKernel]; fun_prop) (by
    filter_upwards with w
    rw [form,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  have sub : {w | ‖B s w‖ ≤ r} ⊆ {w | C ≤ f w} := by
    intro w hw
    change ‖B s w‖ ≤ r at hw
    change C ≤ f w
    rw [form]; dsimp only [C]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hw 2]
  have mono := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono sub)
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=f) (ae_of_all _ (fun w => by rw [form]; positivity)) hi C
  have val := brownian_heat_step hB (0:Space d) hs (sq_pos_of_pos hr)
  change (∫ w, radialHeatKernel d (r^2) ‖0+B s w‖ ∂P) = _ at val
  simp only [zero_add,norm_zero,radialHeatKernel,zero_pow (by decide : 2≠0),neg_zero,zero_div,Real.exp_zero,mul_one] at val
  have av : (∫ w, f w ∂P) ≤ (Real.sqrt s)⁻¹^d := by
    apply val.le.trans
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (Real.sqrt_pos.mpr (show (0:ℝ)<s from hs))
      (Real.sqrt_le_sqrt (by linarith only [sq_nonneg r]))) _
  have bound := ((mul_le_mul_of_nonneg_left mono cp.le).trans mark).trans av
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  apply le_of_mul_le_mul_left _ cp
  apply bound.trans_eq
  dsimp only [C]
  rw [Real.exp_neg,div_pow,inv_pow,inv_pow]
  field_simp

end Capacity.Paper62
