import Paper62.BrownianHeatKernel
import Mathlib.MeasureTheory.Integral.Gamma

/-! The Newtonian potential from the time integral of the heat kernel.
It is allowed to take the value infinity at the origin. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62

def radialGreen (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (radialHeatKernel d t r)

@[fun_prop] theorem measurable_radialGreen (d : ℕ) : Measurable (radialGreen d) := by
  exact (show Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (radialHeatKernel d p.2 p.1)) from
    by unfold radialHeatKernel; fun_prop).lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))

theorem radialGreen_antitone {d : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    radialGreen d R ≤ radialGreen d r := by
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (pow_le_pow_left₀ hr hR 2)) (by linarith [mem_Ioi.mp ht]))) (by positivity)

theorem radialGreen_eq {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) :
    radialGreen d r = ENNReal.ofReal ((r^2/2)^(1-(d:ℝ)/2)*Real.Gamma ((d:ℝ)/2-1)) := by
  have dr : (3:ℝ) ≤ d := by exact_mod_cast hd
  let a := r^2/2
  have ap : 0 < a := by dsimp [a]; positivity
  let p := (d:ℝ)/2
  have pp : 1 < p := by dsimp [p]; linarith
  let f (t : ℝ) := radialHeatKernel d t r
  have heat {t : ℝ} (ht : 0 < t) : f t = t^(-p)*Real.exp (-a/t) := by
    change (Real.sqrt t)⁻¹^d * _ = _
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg_one,← Real.rpow_natCast,← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le]
    congr 1
    · congr 1; dsimp [p]; ring
    · congr 1; dsimp [a]; ring
  have value : (∫ t in Ioi (0:ℝ), f t) = a^(1-p)*Real.Gamma (p-1) := by
    rw [← integral_comp_rpow_Ioi f (by norm_num : (-1:ℝ) ≠ 0)]
    calc
      _ = ∫ t in Ioi (0:ℝ), t^(p-2)*Real.exp (-a*t^(1:ℝ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have tp := mem_Ioi.mp ht
        dsimp only
        rw [heat (Real.rpow_pos_of_pos tp (-1))]
        simp only [abs_neg,abs_one,one_mul,smul_eq_mul,Real.rpow_one]
        rw [← Real.rpow_mul tp.le,← mul_assoc,← Real.rpow_add tp]
        congr 1
        · congr 1; ring
        · rw [Real.rpow_neg_one,div_inv_eq_mul]
      _ = _ := by
        rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ)<1) (by linarith : -1 < p-2) ap]
        simp only [div_one,mul_one,show p-2+1=p-1 by ring,show -(p-1)=1-p by ring]
  have pos : 0 < a^(1-p)*Real.Gamma (p-1) := mul_pos (Real.rpow_pos_of_pos ap _) (Real.Gamma_pos_of_pos (by linarith))
  have hi : IntegrableOn f (Ioi 0) := by
    by_contra hn
    exact pos.ne' (value.symm.trans (integral_undef hn))
  change (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (f t)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun t => by dsimp [f,radialHeatKernel]; positivity)),value]

theorem radialGreen_ratio {d : ℕ} (hd : 3 ≤ d) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    radialGreen d R = ENNReal.ofReal ((r/R)^(d-2))*radialGreen d r := by
  rw [radialGreen_eq hd hR,radialGreen_eq hd hr,← ENNReal.ofReal_mul (by positivity),← mul_assoc]
  apply congrArg ENNReal.ofReal
  apply congrArg (fun u : ℝ => u * Real.Gamma ((d:ℝ)/2-1))
  apply Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
  rw [Real.log_rpow (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity),Real.log_pow,Real.log_div hr.ne' hR.ne',
    Real.log_div (by positivity) (by norm_num),Real.log_div (by positivity) (by norm_num),
    Real.log_pow,Real.log_pow,Nat.cast_sub (by omega : 2 ≤ d)]
  push_cast; ring

/-- Gaussian convolution shifts the lower limit of the heat potential by the elapsed time. -/
theorem brownian_green_convolution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) (z : Space d)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫⁻ w, radialGreen d ‖z+B s w‖ ∂P) =
      ∫⁻ t in Ioi (s:ℝ), ENNReal.ofReal (radialHeatKernel d t ‖z‖) := by
  let := hB.gaussian.isProbabilityMeasure
  let K (t : ℝ) (w : Ω) := radialHeatKernel d t ‖z+B s w‖
  have mB := hB.measurable s
  have mK : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (K p.2 p.1)) := by
    dsimp [K,radialHeatKernel]; fun_prop
  let f (t : ℝ) := ENNReal.ofReal (radialHeatKernel d t ‖z‖)
  change (∫⁻ w, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (K t w) ∂volume ∂P) = _
  rw [lintegral_lintegral_swap mK.aemeasurable]
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), f (t+s) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hi : Integrable (K t) P := (integrable_const ((Real.sqrt t)⁻¹^d)).mono' (by dsimp [K,radialHeatKernel]; fun_prop) (by
        filter_upwards with w
        dsimp [K,radialHeatKernel]
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith [mem_Ioi.mp ht]))))
      dsimp only
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => by dsimp [K,radialHeatKernel]; positivity))]
      exact congrArg ENNReal.ofReal (brownian_heat_step hB z hs ht)
    _ = ∫⁻ t : ℝ, (Ioi (s:ℝ)).indicator f (t+s) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro t
      by_cases ht : 0<t
      · rw [indicator_of_mem (mem_Ioi.mpr ht),indicator_of_mem (show t+(s:ℝ) ∈ Ioi (s:ℝ) from (mem_Ioi.mpr (by linarith)))]
      · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht),indicator_of_notMem (show t+(s:ℝ) ∉ Ioi (s:ℝ) by
          change ¬ (s:ℝ)<t+s; linarith)]
    _ = _ := by rw [lintegral_add_right_eq_self,lintegral_indicator measurableSet_Ioi]

/-- The expected potential of a Brownian increment is bounded by its initial potential. -/
theorem brownian_green_step {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) (z : Space d)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫⁻ w, radialGreen d ‖z+B s w‖ ∂P) ≤ radialGreen d ‖z‖ := by
  rw [brownian_green_convolution hB z hs]
  exact lintegral_mono' (Measure.restrict_mono_set volume (Ioi_subset_Ioi s.coe_nonneg)) le_rfl

end Capacity.Paper62
