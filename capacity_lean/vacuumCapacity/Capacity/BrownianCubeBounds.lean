import Capacity.BrownianFamilyBlocks
import Capacity.BrownianTubeStep

/-! Endpoint bounds for coordinate cubes, derived from the Gaussian law
and Brownian maximal estimate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

def coordinateCube {ι : Type*} (z : ι → ℝ) (r : ℝ) : Set (ι → ℝ) :=
  {v | ∀ i, |v i - z i| ≤ r}

theorem coordinateCube_measurable {ι : Type*} [Countable ι] (z : ι → ℝ) (r : ℝ) :
    MeasurableSet (coordinateCube z r) := by
  simp only [coordinateCube, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le ((measurable_pi_apply i : Measurable (fun v : ι → ℝ ↦ v i)).sub_const (z i)).abs measurable_const

theorem gaussian_density_upper_sqrt {v : ℝ≥0} (hv : 0 < v) (μ z : ℝ) :
    gaussianPDFReal μ v z ≤ 1 / Real.sqrt v := by
  have hnorm : 1 / Real.sqrt (2 * Real.pi * v) ≤ 1 / Real.sqrt v := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hv)
    apply Real.sqrt_le_sqrt
    calc
      (v : ℝ) ≤ 4 * v := by nlinarith [v.coe_nonneg]
      _ ≤ 2 * Real.pi * v := mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) v.coe_nonneg
  have he : Real.exp (-(z - μ) ^ 2 / (2 * v)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by simpa only [mul_one, one_div] using hnorm

theorem gaussian_interval_mass_upper {v : ℝ≥0} (hv : 0 < v)
    (μ a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal μ v).real (Icc (a - r) (a + r)) ≤ 2 * r / Real.sqrt v := by
  have hi : (∫ z in Icc (a - r) (a + r), gaussianPDFReal μ v z) ≤
      ∫ _ : ℝ in Icc (a - r) (a + r), 1 / Real.sqrt v := by
    apply setIntegral_mono_on (integrable_gaussianPDFReal μ v).integrableOn
      (integrableOn_const (μ := volume) isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
    intro z _
    exact gaussian_density_upper_sqrt hv μ z
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hi
  rw [Measure.real, gaussianReal_apply_eq_integral μ hv.ne',
    ENNReal.toReal_ofReal (integral_nonneg (fun z ↦ gaussianPDFReal_nonneg μ v z))]
  convert hi using 1
  ring

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : Fin d → ℝ≥0 → Ω → ℝ}

theorem brownian_cube_endpoint_upper
    (hB : IsBrownianFamily B P) {t : ℝ≥0} (ht : 0 < t)
    (z : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | (fun i ↦ B i t ω) ∈ coordinateCube z r} ≤
      (2 * r / Real.sqrt t) ^ d := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let I := fun i ↦ Icc (z i - r) (z i + r)
  have hind := hB.independent_coordinates.comp (fun _ f ↦ f t) (fun _ ↦ measurable_pi_apply t)
  have heq : {ω | (fun i ↦ B i t ω) ∈ coordinateCube z r} =
      ⋂ i : Fin d, (B i t) ⁻¹' I i := by
    ext ω
    simp only [coordinateCube, mem_ofPred_eq, mem_iInter, mem_preimage, I, mem_Icc, abs_le]
    exact forall_congr' fun i ↦ by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hm := hind.measure_inter_preimage_eq_mul Finset.univ (sets := I) (fun _ _ ↦ measurableSet_Icc)
  simp only [Finset.mem_univ, iInter_true, Function.comp_def] at hm
  rw [heq, Measure.real, hm, ENNReal.toReal_prod]
  have hi i : (P ((B i t) ⁻¹' I i)).toReal ≤ 2 * r / Real.sqrt t := by
    change P.real {ω | B i t ω ∈ Icc (z i - r) (z i + r)} ≤ _
    rw [((hB.coordinate i).toIsPreBrownianReal.hasLaw_eval t).measureReal_eq
      (p := fun v ↦ v ∈ Icc (z i - r) (z i + r)) measurableSet_Icc]
    exact gaussian_interval_mass_upper ht 0 (z i) hr
  calc
    _ ≤ ∏ _i : Fin d, 2 * r / Real.sqrt t :=
      Finset.prod_le_prod (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ hi i)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem brownian_cube_endpoint_lower
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (t : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    1 - (d : ℝ) * t / r ^ 2 ≤
      P.real {ω | (fun i ↦ B i t ω) ∈ coordinateCube 0 r} := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  have hlo := brownian_family_ball_lower hB hBm t (sq_pos_of_pos hr)
  simp only [Fintype.card_fin] at hlo
  apply hlo.trans
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  intro ω hω i
  change |B i t ω - 0| ≤ r
  rw [sub_zero]
  have hs : ∑ j : Fin d, (B j t ω) ^ 2 < r ^ 2 :=
    lt_of_not_ge (fun h ↦ hω ⟨t, ⟨zero_le, le_rfl⟩, h⟩)
  have hi : (B i t ω) ^ 2 ≤ ∑ j : Fin d, (B j t ω) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (B j t ω)) (Finset.mem_univ i)
  have hsq : |B i t ω| ^ 2 ≤ r ^ 2 := by rw [sq_abs]; exact (hi.trans_lt hs).le
  exact (sq_le_sq₀ (abs_nonneg _) hr.le).mp hsq

end Capacity
