import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic

/-! Exponential tilting of jointly Gaussian real variables. These are
derived distribution identities, not hypotheses about the cleaner model. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- A real Gaussian law is determined by its moment-generating function.
The complex-MGF uniqueness theorem applies because Gaussian exponential
moments exist on the whole real line. -/
theorem hasLaw_gaussian_of_mgf [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (m : ℝ) (v : ℝ≥0)
    (hm : ∀ t, mgf X P t = Real.exp (m * t + v * t ^ 2 / 2)) :
    HasLaw X (gaussianReal m v) P := by
  have heq : mgf X P = mgf id (gaussianReal m v) := by
    funext t
    rw [hm, mgf_id_gaussianReal]
  have hdom : integrableExpSet X P = univ := by
    rw [integrableExpSet_eq_of_mgf heq, integrableExpSet_id_gaussianReal]
  refine ⟨hX, ?_⟩
  simpa using Measure.ext_of_complexMGF_eq hX aemeasurable_id
    (funext fun z ↦ eqOn_complexMGF_of_mgf heq (by simp [hdom]))

/-- Gaussian exponential moments, on the original probability space. -/
theorem gaussian_integrable_exp_mul (hX : HasGaussianLaw X P) (a : ℝ) :
    Integrable (fun ω ↦ Real.exp (a * X ω)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  apply (mgf_pos_iff).mp
  rw [mgf_gaussianReal hX.map_eq_gaussianReal]
  exact Real.exp_pos _

/-- Tilting by one coordinate of a jointly Gaussian pair preserves the
variance of the other coordinate and shifts its mean by the covariance. -/
theorem gaussian_tilt_hasLaw
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (a : ℝ) :
    HasLaw X (gaussianReal (P[X] + a * cov[X, Y; P]) Var[X; P].toNNReal)
      (P.tilted (fun ω ↦ a * Y ω)) := by
  have : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  have hX := hXY.fst
  have hY := hXY.snd
  have hQ : IsProbabilityMeasure (P.tilted (fun ω ↦ a * Y ω)) :=
    isProbabilityMeasure_tilted (gaussian_integrable_exp_mul hY a)
  apply hasLaw_gaussian_of_mgf
    (hX.aemeasurable.mono_ac (tilted_absolutelyContinuous P _))
  intro t
  let Z : Ω → ℝ := fun ω ↦ a * Y ω + t * X ω
  have hZ : HasGaussianLaw Z P := hXY.map_fun
    (a • ContinuousLinearMap.snd ℝ ℝ ℝ + t • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hmean : P[Z] = a * P[Y] + t * P[X] := by
    dsimp [Z]
    rw [integral_add (hY.integrable.const_mul a) (hX.integrable.const_mul t),
      integral_const_mul, integral_const_mul]
  have hvar : Var[Z; P] = a ^ 2 * Var[Y; P] + t ^ 2 * Var[X; P] +
      2 * (a * t * cov[X, Y; P]) := by
    dsimp [Z]
    rw [variance_fun_add (hY.memLp_two.const_mul a) (hX.memLp_two.const_mul t),
      variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right, covariance_comm Y X]
    ring
  change (∫ ω, Real.exp (t * X ω) ∂(P.tilted (fun ω ↦ a * Y ω))) = _
  rw [integral_exp_tilted]
  change (∫ ω, Real.exp (Z ω) ∂P) / mgf Y P a = _
  have hnum : (∫ ω, Real.exp (Z ω) ∂P) =
      Real.exp (P[Z] + Var[Z; P] / 2) := by
    simpa [mgf, Real.toNNReal_of_nonneg (variance_nonneg _ _)] using
      mgf_gaussianReal hZ.map_eq_gaussianReal 1
  rw [hnum, mgf_gaussianReal hY.map_eq_gaussianReal,
    Real.coe_toNNReal _ (variance_nonneg _ _),
    Real.coe_toNNReal _ (variance_nonneg _ _),
    hmean, hvar, ← Real.exp_sub]
  congr 1
  ring

/-- A finite-dimensional linear functional commutes with covariance. -/
theorem covariance_linear_pi [IsFiniteMeasure P] {ι : Type*} [Fintype ι] {Z : Ω → ι → ℝ}
    (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P) (hY : MemLp Y 2 P)
    (L : (ι → ℝ) →L[ℝ] ℝ) :
    cov[fun ω ↦ L (Z ω), Y; P] = L (fun i ↦ cov[fun ω ↦ Z ω i, Y; P]) := by
  classical
  have hL (z : ι → ℝ) :
      L z = ∑ i, z i * L (fun j ↦ if i = j then 1 else 0) :=
    L.toLinearMap.pi_apply_eq_sum_univ z
  rw [hL (fun i ↦ cov[fun ω ↦ Z ω i, Y; P])]
  conv_lhs => arg 1; ext ω; rw [hL]
  rw [covariance_fun_sum_left (fun i ↦ (hZ i).mul_const _) hY]
  simp_rw [covariance_mul_const_left]

/-- The complete finite-dimensional law under a Gaussian endpoint tilt.
Subtracting the derived covariance shift restores the original joint law. -/
theorem gaussian_tilt_pi_shift_law {ι : Type*} [Fintype ι] {Z : Ω → ι → ℝ}
    (hZY : HasGaussianLaw (fun ω ↦ (Z ω, Y ω)) P) (a : ℝ) :
    HasLaw (fun ω i ↦ Z ω i - a * cov[fun ω ↦ Z ω i, Y; P]) (P.map Z)
      (P.tilted (fun ω ↦ a * Y ω)) := by
  classical
  have : IsProbabilityMeasure P := hZY.isProbabilityMeasure
  have hZ := hZY.fst
  have hY := hZY.snd
  have : IsProbabilityMeasure (P.tilted (fun ω ↦ a * Y ω)) :=
    isProbabilityMeasure_tilted (gaussian_integrable_exp_mul hY a)
  let Q := P.tilted (fun ω ↦ a * Y ω)
  let v : ι → ℝ := fun i ↦ cov[fun ω ↦ Z ω i, Y; P]
  let U : Ω → ι → ℝ := fun ω i ↦ Z ω i - a * v i
  have hmZ : AEMeasurable Z Q := hZ.aemeasurable.mono_ac (tilted_absolutelyContinuous P _)
  have hmU : AEMeasurable U Q := hmZ.sub_const (a • v)
  refine ⟨hmU, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  have hpair : HasGaussianLaw (fun ω ↦ (L (Z ω), Y ω)) P :=
    hZY.map_fun ((L.comp (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ))
  have hcov : cov[fun ω ↦ L (Z ω), Y; P] = L v :=
    covariance_linear_pi (fun i ↦ (hZ.eval i).memLp_two) hY.memLp_two L
  have hshift := gaussianReal_sub_const (gaussian_tilt_hasLaw hpair a) (a * L v)
  rw [hcov] at hshift
  have hshift' : HasLaw (fun ω ↦ L (U ω))
      (gaussianReal P[fun ω ↦ L (Z ω)] Var[fun ω ↦ L (Z ω); P].toNNReal) Q := by
    convert hshift using 1
    · funext ω
      change L (Z ω - a • v) = L (Z ω) - a * L v
      simp
    · congr 1
      ring
  have hmap : Q.map (fun ω ↦ L (U ω)) = P.map (fun ω ↦ L (Z ω)) :=
    hshift'.map_eq.trans hpair.fst.map_eq_gaussianReal.symm
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hmU,
    AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hZ.aemeasurable]
  change charFun (Q.map (fun ω ↦ L (U ω))) 1 = _
  rw [hmap]
  rfl

/-- A pointwise upper bound on the normalized density gives the
probability comparison needed for path events. No measurability of the
event is required: the bound holds for its outer measure as well. -/
theorem tilted_probability_le [IsFiniteMeasure P] (f : Ω → ℝ) (S : Set Ω)
    {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ ω ∈ S, Real.exp (f ω) / (∫ z, Real.exp (f z) ∂P) ≤ b) :
    (P.tilted f).real S ≤ b * P.real S := by
  have h : P.tilted f S ≤ ENNReal.ofReal b * P S := by
    rw [tilted_apply]
    calc
      _ ≤ ∫⁻ ω in S, ENNReal.ofReal b ∂P :=
        setLIntegral_mono measurable_const (fun ω hω ↦ ENNReal.ofReal_le_ofReal (hd ω hω))
      _ = _ := by simp
  have ht := ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness) |>.mpr h
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] using ht

end Capacity
