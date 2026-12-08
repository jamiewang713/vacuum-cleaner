import Capacity.BrownianCubeBounds

/-! Gaussian endpoint lower bounds at any fixed number of standard deviations.
This keeps the dependence on the variance normalization explicit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

def gaussianBoxDensityFloor (M : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2 / 2))

theorem gaussianBoxDensityFloor_pos (M : ℝ) : 0 < gaussianBoxDensityFloor M := by
  unfold gaussianBoxDensityFloor
  positivity

theorem gaussianBoxDensityFloor_one : gaussianBoxDensityFloor 1 = gaussianUnitDensityFloor := by
  norm_num [gaussianBoxDensityFloor, gaussianUnitDensityFloor]

theorem gaussian_density_lower_in_scaled_box {v : ℝ≥0} (hv : 0 < v)
    {M z : ℝ} (hM : 0 ≤ M) (hz : |z| ≤ M * Real.sqrt v) :
    gaussianBoxDensityFloor M / Real.sqrt v ≤ gaussianPDFReal 0 v z := by
  have hvr : (0 : ℝ) < v := hv
  have hsq : z ^ 2 ≤ M ^ 2 * (v : ℝ) := by
    have h := (sq_le_sq₀ (abs_nonneg z) (mul_nonneg hM (Real.sqrt_nonneg _))).mpr hz
    simpa only [sq_abs, mul_pow, Real.sq_sqrt hvr.le] using h
  have he : Real.exp (-(M ^ 2 / 2)) ≤ Real.exp (-z ^ 2 / (2 * v)) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * v)).mpr
    nlinarith
  calc
    _ = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(M ^ 2 / 2)) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv]
      unfold gaussianBoxDensityFloor
      ring
    _ ≤ gaussianPDFReal 0 v z := by
      unfold gaussianPDFReal
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left he (by positivity)

theorem gaussian_interval_mass_lower_in_scaled_box {v : ℝ≥0} (hv : 0 < v)
    {M a w : ℝ} (hM : 0 ≤ M) (hw : 0 < w)
    (hnear : |a| + w ≤ M * Real.sqrt v) :
    2 * w * gaussianBoxDensityFloor M / Real.sqrt v ≤
      (gaussianReal 0 v).real (Icc (a - w) (a + w)) := by
  have hi : (∫ _ : ℝ in Icc (a - w) (a + w), gaussianBoxDensityFloor M / Real.sqrt v) ≤
      ∫ z in Icc (a - w) (a + w), gaussianPDFReal 0 v z := by
    apply setIntegral_mono_on (integrableOn_const (μ := volume) isCompact_Icc.measure_lt_top.ne)
      (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Icc
    intro z hz
    apply gaussian_density_lower_in_scaled_box hv hM
    apply abs_le.mpr
    constructor <;> linarith [hz.1, hz.2, neg_abs_le a, le_abs_self a]
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hi
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv.ne',
    ENNReal.toReal_ofReal (integral_nonneg (fun z ↦ gaussianPDFReal_nonneg 0 v z))]
  convert hi using 1
  ring

/-- The scalar kappa is bounded by an explicit analytic expression, not by
an assumed probability estimate. It permits useful coarser constants. -/
theorem brownian_cube_endpoint_density_lower_of_radius
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B P) {t : ℝ≥0} (ht : 0 < t)
    {M κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hκM : κ ≤ gaussianBoxDensityFloor M)
    (q : Fin d → ℝ) {w : ℝ} (hw : 0 < w)
    (hnear : ∀ i, |q i| + w ≤ M * Real.sqrt t) :
    (2 * κ * w / Real.sqrt t) ^ d ≤
      P.real {ω | (fun i ↦ B i t ω) ∈ coordinateCube q w} := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let I := fun i ↦ Icc (q i - w) (q i + w)
  have hind := hB.independent_coordinates.comp (fun _ f ↦ f t) (fun _ ↦ measurable_pi_apply t)
  have heq : {ω | (fun i ↦ B i t ω) ∈ coordinateCube q w} =
      ⋂ i : Fin d, (B i t) ⁻¹' I i := by
    ext ω
    simp only [coordinateCube, mem_ofPred_eq, mem_iInter, mem_preimage, I, mem_Icc, abs_le]
    exact forall_congr' fun i ↦ by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hm := hind.measure_inter_preimage_eq_mul Finset.univ (sets := I) (fun _ _ ↦ measurableSet_Icc)
  simp only [Finset.mem_univ, iInter_true, Function.comp_def] at hm
  have hi i : 2 * κ * w / Real.sqrt t ≤ (P ((B i t) ⁻¹' I i)).toReal := by
    change _ ≤ P.real {ω | B i t ω ∈ Icc (q i - w) (q i + w)}
    rw [((hB.coordinate i).toIsPreBrownianReal.hasLaw_eval t).measureReal_eq
      (p := fun v ↦ v ∈ Icc (q i - w) (q i + w)) measurableSet_Icc]
    apply le_trans _ (gaussian_interval_mass_lower_in_scaled_box ht hM hw (hnear i))
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hκM hw.le])
      (Real.sqrt_nonneg _)
  rw [heq, Measure.real, hm, ENNReal.toReal_prod]
  calc
    _ = ∏ _i : Fin d, 2 * κ * w / Real.sqrt t := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ ↦ by positivity) (fun i _ ↦ hi i)

end Capacity
