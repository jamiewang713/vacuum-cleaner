import Paper62.RealBrownianExistence
import Capacity.BrownianMotionData
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! A standard Euclidean Brownian source, built from independent copies
of the real continuous process. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Capacity.Paper62

theorem exists_standard_brownian_motion (d : ℕ) :
    ∃ (P : Measure (Fin d → ℕ → ℝ)) (B : ℝ≥0 → (Fin d → ℕ → ℝ) → Space d),
      IsProbabilityMeasure P ∧ StandardBrownianMotion B P := by
  classical
  obtain ⟨Q,hQ,hB⟩ := exists_real_brownian_motion
  let := hQ
  let P := Measure.pi (fun _ : Fin d => Q)
  let V (t : ℝ≥0) (x : Fin d → ℕ → ℝ) : Space d := WithLp.toLp 2 (fun i => dyadicExtension (x i) t)
  have eval (i : Fin d) : HasLaw (fun x : Fin d → ℕ → ℝ => x i) Q P :=
    (measurePreserving_eval (fun _ : Fin d => Q) i).hasLaw
  have hg : IsGaussianProcess V P := by
    constructor
    intro I
    let F (x : ℕ → ℝ) (t : I) := dyadicExtension x t
    have mf : Measurable F := measurable_pi_lambda _ (fun t => measurable_dyadicExtension_eval t)
    have hgauss (i : Fin d) : HasGaussianLaw (fun x : Fin d → ℕ → ℝ => F (x i)) P :=
      ((hB.hasLaw I).comp (eval i)).hasGaussianLaw
    have hind : iIndepFun (fun i (x : Fin d → ℕ → ℝ) => F (x i)) P :=
      iIndepFun_pi (fun _ => mf.aemeasurable)
    let L : (Fin d → I → ℝ) →ₗ[ℝ] (I → Space d) :=
      { toFun := fun v t => WithLp.toLp 2 (fun i => v i t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (iIndepFun.hasGaussianLaw hgauss hind).map L.toContinuousLinearMap
  refine ⟨P,V,inferInstance,⟨fun t => ?_,hg,fun t => ?_,fun i j s t => ?_,?_⟩⟩
  · exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_lambda _ fun i =>
      (measurable_dyadicExtension_eval t).comp (measurable_pi_apply i))
  · ext i
    change (EuclideanSpace.proj i) (∫ x, V t x ∂P) = 0
    rw [← (EuclideanSpace.proj i).integral_comp_comm (hg.hasGaussianLaw_eval t).integrable]
    exact ((eval i).integral_comp (measurable_dyadicExtension_eval t).aestronglyMeasurable).trans (hB.integral_eval t)
  · by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      exact ((eval i).covariance_fun_comp (measurable_dyadicExtension_eval s).aemeasurable
        (measurable_dyadicExtension_eval t).aemeasurable).trans (hB.covariance_eval s t)
    · rw [if_neg he]
      have hind : iIndepFun (fun i (x : Fin d → ℕ → ℝ) => x i) P :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      exact ((hind.indepFun he).comp (measurable_dyadicExtension_eval s)
        (measurable_dyadicExtension_eval t)).covariance_eq_zero
        (((hg.hasGaussianLaw_eval s).map (EuclideanSpace.proj i)).memLp_two)
        (((hg.hasGaussianLaw_eval t).map (EuclideanSpace.proj j)).memLp_two)
  · exact Filter.Eventually.of_forall fun x =>
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp
        (continuous_pi fun i => (dyadicExtension (x i)).continuous)

end Capacity.Paper62
