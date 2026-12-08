import Capacity.BrownianMaximal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A quantitative Brownian tube step: the endpoint follows a prescribed
small displacement and the entire intervening path stays in a fixed ball.
The probability is proved from the Gaussian density and the maximal bound. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace Capacity

def gaussianUnitDensityFloor : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ))

theorem gaussianUnitDensityFloor_pos : 0 < gaussianUnitDensityFloor := by
  unfold gaussianUnitDensityFloor
  positivity

/-- A uniform density bound within one standard deviation of the mean. -/
theorem gaussian_density_lower_near_zero {v : ℝ≥0} (hv : 0 < v)
    {z : ℝ} (hz : |z| ≤ Real.sqrt v) :
    gaussianUnitDensityFloor / Real.sqrt v ≤ gaussianPDFReal 0 v z := by
  have hvr : (0 : ℝ) < v := hv
  have hsq : z ^ 2 ≤ (v : ℝ) := by
    have h := mul_self_le_mul_self (abs_nonneg z) hz
    nlinarith [sq_abs z, Real.sq_sqrt hvr.le]
  have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-z ^ 2 / (2 * v)) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * v)).mpr
    linarith
  calc
    gaussianUnitDensityFloor / Real.sqrt v =
        (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv]
      unfold gaussianUnitDensityFloor
      ring
    _ ≤ gaussianPDFReal 0 v z := by
      unfold gaussianPDFReal
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- A Gaussian endpoint interval of radius `r`, lying within one standard
deviation of zero, has this explicit positive probability. -/
theorem gaussian_interval_mass_lower {v : ℝ≥0} (hv : 0 < v)
    {a r : ℝ} (hr : 0 < r) (hnear : |a| + r ≤ Real.sqrt v) :
    2 * r * gaussianUnitDensityFloor / Real.sqrt v ≤
      (gaussianReal 0 v).real (Icc (a - r) (a + r)) := by
  have hmono : (∫ _ : ℝ in Icc (a - r) (a + r), gaussianUnitDensityFloor / Real.sqrt v) ≤
      ∫ z in Icc (a - r) (a + r), gaussianPDFReal 0 v z := by
    apply setIntegral_mono_on (integrableOn_const (μ := volume) isCompact_Icc.measure_lt_top.ne)
      (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Icc
    intro z hz
    apply gaussian_density_lower_near_zero hv
    apply abs_le.mpr
    have hleft := neg_abs_le a
    have hright := le_abs_self a
    constructor <;> linarith [hz.1, hz.2]
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hmono
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv.ne',
    ENNReal.toReal_ofReal (integral_nonneg (fun z ↦ gaussianPDFReal_nonneg 0 v z))]
  convert hmono using 1
  ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Endpoint control together with control of the whole short path. -/
def brownianTubeStepEvent (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (a r u : ℝ) : Set Ω :=
  {ω | B T ω ∈ Icc (a - r) (a + r) ∧ ∀ t ∈ Icc 0 T, |B t ω| < u}

/-- Only evaluations through the block endpoint are needed to know the
whole tube event. This can be used with the raw-past sigma algebra. -/
theorem brownianTubeStepEvent_measurable
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0)
    (hBm : ∀ t ≤ T, Measurable (B t)) (a r u : ℝ) :
    MeasurableSet (brownianTubeStepEvent B T a r u) := by
  have heq : brownianTubeStepEvent B T a r u =
      {ω | B T ω ∈ Icc (a - r) (a + r)} \ brownianMaxEvent B T u := by
    ext ω
    simp only [brownianTubeStepEvent, brownianMaxEvent, mem_sdiff, mem_ofPred_eq,
      not_exists, not_and, not_le]
  rw [heq]
  have hend : MeasurableSet {ω | B T ω ∈ Icc (a - r) (a + r)} :=
    (hBm T le_rfl) measurableSet_Icc
  exact MeasurableSet.diff hend (brownianMaxEvent_measurable hcont T hBm u)

/-- The explicit fresh-block probability estimate. It holds for the
original almost-surely continuous Brownian process. -/
theorem brownian_tube_step_lower
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {T : ℝ≥0} (hT : 0 < T) {a r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hnear : |a| + r ≤ Real.sqrt T) :
    2 * r * gaussianUnitDensityFloor / Real.sqrt T - (T : ℝ) / u ^ 2 ≤
      P.real (brownianTubeStepEvent B T a r u) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let E := {ω | B T ω ∈ Icc (a - r) (a + r)}
  let A := brownianMaxEvent B T u
  have heq : brownianTubeStepEvent B T a r u = E \ A := by
    ext ω
    simp only [brownianTubeStepEvent, E, A, brownianMaxEvent, mem_sdiff,
      mem_ofPred_eq, not_exists, not_and, not_le]
  have hend : 2 * r * gaussianUnitDensityFloor / Real.sqrt T ≤ P.real E := by
    change _ ≤ P.real {ω | B T ω ∈ Icc (a - r) (a + r)}
    rw [(hB.toIsPreBrownianReal.hasLaw_eval T).measureReal_eq
      (p := fun z ↦ z ∈ Icc (a - r) (a + r)) measurableSet_Icc]
    exact gaussian_interval_mass_lower hT hr hnear
  have hmax := brownian_maximal_bound_ae hB hBm T hu
  rw [heq]
  exact (sub_le_sub hend hmax).trans (le_measureReal_sdiff (μ := P))

end Capacity
