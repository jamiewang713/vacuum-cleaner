import Paper62.BrownianGreenPotential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The smoothed Newtonian potential used for late Brownian returns on page 23. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity.Paper62

/-- Translating the Gaussian mean can only decrease the expected Newtonian potential. -/
theorem brownian_green_shift_le_center {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) (z : Space d) {t : ℝ≥0} (ht : 0<t) :
    (∫⁻ w, radialGreen d ‖z+B t w‖ ∂P) ≤ ∫⁻ w, radialGreen d ‖B t w‖ ∂P := by
  have centered := brownian_green_convolution hB (0 : Space d) ht
  simp only [zero_add,norm_zero] at centered
  rw [brownian_green_convolution hB z ht,centered]
  apply setLIntegral_mono' measurableSet_Ioi
  intro u hu
  apply ENNReal.ofReal_le_ofReal
  dsimp only [radialHeatKernel]
  simp only [zero_pow (by decide : 2≠0),neg_zero,zero_div,Real.exp_zero,mul_one]
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith only [mem_Ioi.mp hu,t.coe_nonneg])

/-- Exact centered expectation in heat-kernel normalization. Dividing by the potential
at radius one gives the negative moment of order d-2. -/
theorem brownian_green_center {d : ℕ} (hd : 3≤d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) {t : ℝ≥0} (ht : 0<t) :
    (∫⁻ w, radialGreen d ‖B t w‖ ∂P) =
      ENNReal.ofReal ((t:ℝ)^(1-(d:ℝ)/2)/((d:ℝ)/2-1)) := by
  have dr : (3:ℝ)≤d := by exact_mod_cast hd
  have tp : (0:ℝ)<t := ht
  let p : ℝ := -(d:ℝ)/2
  have hp : p < -1 := by dsimp [p]; linarith only [dr]
  have eq := brownian_green_convolution hB (0 : Space d) ht
  simp only [zero_add,norm_zero] at eq
  rw [eq]
  calc
    _ = ∫⁻ u in Ioi (t:ℝ), ENNReal.ofReal (u^p) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have up := tp.trans (mem_Ioi.mp hu)
      apply congrArg ENNReal.ofReal
      simp only [radialHeatKernel,zero_pow (by decide : 2≠0),neg_zero,zero_div,Real.exp_zero,mul_one]
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg_one,← Real.rpow_natCast,← Real.rpow_mul up.le,← Real.rpow_mul up.le]
      congr 1
      dsimp [p]; ring
    _ = ENNReal.ofReal (∫ u in Ioi (t:ℝ), u^p) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp tp)
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(t:ℝ)))] with u hu
      exact Real.rpow_nonneg (tp.trans (mem_Ioi.mp hu)).le _
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt hp tp,show p+1=1-(d:ℝ)/2 by dsimp [p]; ring]
      congr 1
      rw [show 1-(d:ℝ)/2 = -((d:ℝ)/2-1) by ring, neg_div_neg_eq]

/-- The expected potential at time t is bounded by the potential at distance √t,
uniformly over the starting point for d ≥ 6. -/
theorem brownian_late_potential {d : ℕ} (hd : 6≤d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) (z : Space d) {t : ℝ≥0} (ht : 0<t) :
    (∫⁻ w, radialGreen d ‖z+B t w‖ ∂P) ≤ radialGreen d (Real.sqrt t) := by
  have dr : (6:ℝ)≤d := by exact_mod_cast hd
  have tp : (0:ℝ)<t := ht
  apply (brownian_green_shift_le_center hB z ht).trans
  rw [brownian_green_center (by omega) hB ht,radialGreen_eq (by omega) (Real.sqrt_pos.mpr tp),Real.sq_sqrt tp.le]
  apply ENNReal.ofReal_le_ofReal
  have a : 2≤(d:ℝ)/2-1 := by linarith only [dr]
  have gamma : 1 ≤ Real.Gamma ((d:ℝ)/2-1) := by
    exact Real.Gamma_two.symm.le.trans (Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr le_rfl) a a)
  apply (div_le_self (Real.rpow_nonneg tp.le _) (by linarith only [a])).trans
  exact (Real.rpow_le_rpow_of_nonpos (by positivity : 0<(t:ℝ)/2) (by linarith only [tp]) (by linarith only [dr])).trans
    (le_mul_of_one_le_right (by positivity) gamma)

end Capacity.Paper62
