import Paper62.BrownianTrajectorySplit
import Mathlib.Probability.Independence.Integration

/-! Gaussian convolution for the heat potential in the page 15 hitting
bound. The common spatial normalization cancels in the hitting ratio. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62

def radialHeatKernel (d : ℕ) (t r : ℝ) : ℝ :=
  (Real.sqrt t)⁻¹^d * Real.exp (-r^2/(2*t))

private theorem scalar_heat_step (a : ℝ) {t : ℝ} (ht : 0 < t) {s : ℝ≥0} (hs : 0 < s) :
    (∫ x, (Real.sqrt t)⁻¹*Real.exp (-(a+x)^2/(2*t)) ∂gaussianReal 0 s) =
      (Real.sqrt (t+s))⁻¹*Real.exp (-a^2/(2*(t+s))) := by
  have sp : (0:ℝ) < s := hs
  let u : ℝ≥0 := ⟨(s:ℝ)*t/(t+s),by positivity⟩
  let m := -a*s/(t+s)
  have up : 0 < u := div_pos (mul_pos sp ht) (add_pos ht sp)
  have peak : (Real.sqrt (2*Real.pi*s))⁻¹*(Real.sqrt t)⁻¹ =
      (Real.sqrt (t+s))⁻¹*(Real.sqrt (2*Real.pi*u))⁻¹ := by
    rw [← mul_inv,← mul_inv,← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    congr 2
    change 2*Real.pi*s*t = (t+s)*(2*Real.pi*((s:ℝ)*t/(t+s)))
    field_simp
  have expo (x : ℝ) : -x^2/(2*s) + -(a+x)^2/(2*t) =
      -a^2/(2*(t+s)) + -(x-m)^2/(2*u) := by
    change -x^2/(2*(s:ℝ)) + -(a+x)^2/(2*t) =
      -a^2/(2*(t+s)) + -(x-(-a*s/(t+s)))^2/(2*((s:ℝ)*t/(t+s)))
    field_simp
    ring
  rw [gaussianReal_of_var_ne_zero _ hs.ne',integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF ..) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  calc
    _ = ∫ x : ℝ, ((Real.sqrt (t+s))⁻¹*Real.exp (-a^2/(2*(t+s))))*gaussianPDFReal m u x := by
      apply integral_congr_ae; filter_upwards with x
      rw [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul]
      simp only [gaussianPDFReal_def,sub_zero]
      calc
        _ = ((Real.sqrt (2*Real.pi*s))⁻¹*(Real.sqrt t)⁻¹)*Real.exp (-x^2/(2*s) + -(a+x)^2/(2*t)) := by rw [Real.exp_add]; ring
        _ = _ := by rw [peak,expo,Real.exp_add]; ring
    _ = _ := by rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ up.ne',mul_one]

/-- The heat kernel at a Brownian endpoint has its initial value with the
elapsed time added to the variance. The spatial center is arbitrary. -/
theorem brownian_heat_step {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) (z : Space d)
    {s : ℝ≥0} (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    (∫ w, radialHeatKernel d t ‖z+B s w‖ ∂P) = radialHeatKernel d (t+s) ‖z‖ := by
  have prod (u : ℝ) (y : Space d) : radialHeatKernel d u ‖y‖ =
      ∏ i, ((Real.sqrt u)⁻¹*Real.exp (-(y i)^2/(2*u))) := by
    rw [radialHeatKernel,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← Real.exp_sum,EuclideanSpace.real_norm_sq_eq,← Finset.sum_div,← Finset.sum_neg_distrib]
  let fam := brownian_family_of_euclidean hB.gaussian hB.mean hB.covariance hB.continuous_paths
  let X (i : Fin d) (w : Ω) := B s w i
  let f (i : Fin d) (x : ℝ) := (Real.sqrt t)⁻¹*Real.exp (-(z i+x)^2/(2*t))
  have mx (i) : Measurable (X i) := (EuclideanSpace.proj i).continuous.measurable.comp (hB.measurable s)
  have mf (i) : Measurable (f i) := by dsimp [f]; fun_prop
  have ind : iIndepFun X P := fam.independent_coordinates.comp (fun _ v => v s) (fun _ => measurable_pi_apply _)
  simp_rw [prod]
  change (∫ w, ∏ i, f i (X i w) ∂P) = _
  rw [ind.integral_fun_prod_comp (fun i => (mx i).aemeasurable) (fun i => (mf i).aestronglyMeasurable)]
  apply Finset.prod_congr rfl
  intro i _
  have law := (fam.coordinate i).toIsPreBrownianReal.hasLaw_eval s
  change HasLaw (X i) (gaussianReal 0 s) P at law
  rw [← integral_map (mx i).aemeasurable (mf i).aestronglyMeasurable,law.map_eq]
  exact scalar_heat_step (z i) ht hs

end Capacity.Paper62
