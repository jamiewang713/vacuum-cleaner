import Capacity.BrownianEuclideanMaximal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Orthogonal changes of coordinates preserve the Brownian law.
The covariance calculation uses the given joint Gaussian data and derives
the required rotation invariance; no invariance assumption is added. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {V : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

/-- Isotropic coordinate covariance determines covariance in every direction. -/
theorem brownian_inner_covariance
    (hG : IsGaussianProcess V P)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (x y : EuclideanSpace ℝ ι) (s t : ℝ≥0) :
    cov[fun ω ↦ inner ℝ x (V s ω), fun ω ↦ inner ℝ y (V t ω); P] =
      (min s t : ℝ≥0) * inner ℝ x y := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have he (a b : EuclideanSpace ℝ ι) : inner ℝ a b = ∑ i, a i * b i := by
    simp [PiLp.inner_apply, mul_comm]
  have hm (i : ι) (u : ℝ≥0) : MemLp (fun ω ↦ V u ω i) 2 P :=
    ((hG.hasGaussianLaw_eval u).map (EuclideanSpace.proj i)).memLp_two
  simp_rw [he]
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hm i s).const_mul (x i))
    (fun i ↦ (hm i t).const_mul (y i))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  simp only [apply_ite, NNReal.coe_zero, mul_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- Every orthogonal change of coordinates gives the same standard Brownian
family law. Joint Gaussianity, means, covariance, and continuity are proved. -/
theorem brownian_family_after_isometry
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    IsBrownianFamily (fun i t ω ↦ e (V t ω) i) P where
  gaussian := by
    apply hG.of_isGaussianProcess
    intro q
    refine ⟨{q.2}, ((EuclideanSpace.proj q.1).comp e.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (ContinuousLinearMap.proj (⟨q.2, by simp⟩ : ({q.2} : Finset ℝ≥0))), ?_⟩
    intro ω
    rfl
  mean i t := by
    let f := (EuclideanSpace.proj i).comp e.toContinuousLinearEquiv.toContinuousLinearMap
    change (∫ ω, f (V t ω) ∂P) = 0
    rw [f.integral_comp_comm (hG.hasGaussianLaw_eval t).integrable, hmean, map_zero]
  covariance i j s t := by
    have he (k : ι) (v : EuclideanSpace ℝ ι) :
        e v k = inner ℝ (e.symm (EuclideanSpace.single k 1)) v := by
      rw [← e.inner_map_map, e.apply_symm_apply, EuclideanSpace.inner_single_left]
      simp
    simp_rw [he]
    rw [brownian_inner_covariance hG hcov, e.symm.inner_map_map,
      EuclideanSpace.inner_single_left]
    by_cases hij : i = j <;> simp [hij]
  cont i := hcont.mono fun ω hω ↦
    (EuclideanSpace.proj i).continuous.comp (e.continuous.comp hω)

/-- A derived orthogonal map sends any vector onto the chosen positive axis.
Mathlib's reflection theorem also covers the zero vector. -/
theorem exists_isometry_to_axis (z : EuclideanSpace ℝ ι) (i₀ : ι) :
    ∃ e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      e z = EuclideanSpace.single i₀ ‖z‖ := by
  let w : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ ‖z‖
  have hnorm : ‖z‖ = ‖w‖ := by simp [w]
  exact ⟨(ℝ ∙ (z - w))ᗮ.reflection, Submodule.reflection_sub hnorm⟩

end Capacity
