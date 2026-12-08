import Capacity.IndependentBlockTruncation
import Capacity.PoissonPathIsotropy
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Centering and isotropic covariance of radially truncated block endpoints.
These KMT hypotheses are consequences of the original rotational symmetry;
they are not new stochastic assumptions on the cleaner.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal RealInnerProductSpace

namespace Capacity

theorem truncateVector_isometry {d : ℕ} (R : ℝ)
    (T : Space d ≃ₗᵢ[ℝ] Space d) (x : Space d) :
    truncateVector R (T x) = T (truncateVector R x) := by
  unfold truncateVector
  rw [T.norm_map]
  split_ifs <;> simp

theorem truncatedEndpointLaw_isometry {d : ℕ} (ν : Measure (Path d))
    (hrot : ∀ T : Space d ≃ₗᵢ[ℝ] Space d, ν.map (fun w t => T (w t)) = ν)
    (m : ℕ) (R : ℝ) (T : Space d ≃ₗᵢ[ℝ] Space d) :
    (truncatedEndpointLaw ν m R).map T = truncatedEndpointLaw ν m R := by
  have hpath : Measurable (fun w : Path d => fun t => T (w t)) := by fun_prop
  unfold truncatedEndpointLaw
  rw [Measure.map_map T.continuous.measurable (measurable_truncatedEndpoint m R)]
  have he : T ∘ truncatedEndpoint m R = truncatedEndpoint m R ∘ (fun w t => T (w t)) := by
    funext w
    exact (truncateVector_isometry R T (w m)).symm
  rw [he, ← Measure.map_map (measurable_truncatedEndpoint m R) hpath, hrot]

theorem isotropic_integral_inner_pow_eq {d : ℕ} (ν : Measure (Space d))
    (hrot : ∀ T : Space d ≃ₗᵢ[ℝ] Space d, ν.map T = ν)
    {a b : Space d} (hab : ‖a‖ = ‖b‖) (p : ℕ) :
    (∫ y, ⟪a, y⟫ ^ p ∂ν) = ∫ y, ⟪b, y⟫ ^ p ∂ν := by
  let T := (ℝ ∙ (a - b))ᗮ.reflection
  have hT : T a = b := Submodule.reflection_sub hab
  calc
    _ = ∫ y, ⟪b, T y⟫ ^ p ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        change ⟪a, y⟫ ^ p = ⟪b, T y⟫ ^ p
        rw [← hT, T.inner_map_map])
    _ = ∫ y, ⟪b, y⟫ ^ p ∂ν.map T :=
      (integral_map T.continuous.measurable.aemeasurable
        (show Measurable (fun y : Space d => ⟪b, y⟫ ^ p) by fun_prop).aestronglyMeasurable).symm
    _ = _ := by rw [hrot]

theorem isotropic_mean_zero {d : ℕ} (ν : Measure (Space d))
    (hrot : ∀ T : Space d ≃ₗᵢ[ℝ] Space d, ν.map T = ν) : (∫ y, y ∂ν) = 0 := by
  have h := integral_map (LinearIsometryEquiv.neg ℝ : Space d ≃ₗᵢ[ℝ] Space d).continuous.measurable.aemeasurable
    (show AEStronglyMeasurable (fun y : Space d => y) (ν.map (LinearIsometryEquiv.neg ℝ)) from
      measurable_id.aestronglyMeasurable)
  rw [hrot] at h
  have he : (∫ y, y ∂ν) = -(∫ y, y ∂ν) := by
    change (∫ y : Space d, y ∂ν) = ∫ y : Space d, -y ∂ν at h
    rwa [integral_neg] at h
  ext i
  have hi := congrArg (fun y : Space d => y i) he
  change (∫ y, y ∂ν) i = 0
  change (∫ y, y ∂ν) i = -(∫ y, y ∂ν) i at hi
  linarith

theorem bounded_isotropic_covariance {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (hrot : ∀ T : Space d ≃ₗᵢ[ℝ] Space d, ν.map T = ν)
    {R : ℝ} (hbound : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (i₀ : Fin d) :
    ∀ i j : Fin d, cov[fun y : Space d => y i, fun y : Space d => y j; ν] =
      if i = j then ∫ y, (y i₀) ^ 2 ∂ν else 0 := by
  have hid : Integrable (fun y : Space d => y) ν :=
    (MemLp.of_bound (p := (1 : ℝ≥0∞)) (by fun_prop) R hbound).integrable le_rfl
  have hmean (i : Fin d) : (∫ y : Space d, y i ∂ν) = 0 := by
    change (∫ y : Space d, (EuclideanSpace.proj i) y ∂ν) = 0
    rw [(EuclideanSpace.proj i).integral_comp_comm hid, isotropic_mean_zero ν hrot, map_zero]
  have hcoord (i : Fin d) : MemLp (fun y : Space d => y i) 2 ν := by
    apply MemLp.of_bound (by fun_prop) R
    filter_upwards [hbound] with y hy
    exact (PiLp.norm_apply_le y i).trans hy
  have hi (i : Fin d) : Integrable (fun y : Space d => (y i) ^ 2) ν := by
    have h : Integrable (fun y : Space d => y i * y i) ν :=
      (hcoord i).integrable_mul (hcoord i)
    simpa only [pow_two] using h
  let e := fun i : Fin d => EuclideanSpace.single i (1 : ℝ)
  have he (i : Fin d) (y : Space d) : ⟪e i, y⟫ = y i := by
    simp [e, EuclideanSpace.inner_single_left]
  have hdiag (i : Fin d) : (∫ y : Space d, (y i) ^ 2 ∂ν) = ∫ y, (y i₀) ^ 2 ∂ν := by
    simpa only [he] using isotropic_integral_inner_pow_eq ν hrot
      (a := e i) (b := e i₀) (by simp [e]) 2
  intro i j
  simp only [covariance, hmean, sub_zero]
  by_cases hij : i = j
  · subst j
    simpa only [ite_true, ← pow_two] using hdiag i
  · rw [if_neg hij]
    have horth : ⟪e i, e j⟫ = 0 := by
      simp [e, EuclideanSpace.inner_single_left, hij]
    have hn : ‖e i + e j‖ = ‖e i - e j‖ := by
      have hplus := norm_add_sq_real (e i) (e j)
      have hminus := norm_sub_sq_real (e i) (e j)
      rw [horth] at hplus hminus
      nlinarith [norm_nonneg (e i + e j), norm_nonneg (e i - e j)]
    have hp := isotropic_integral_inner_pow_eq ν hrot hn 2
    simp only [inner_add_left, inner_sub_left, he] at hp
    have hprod : Integrable (fun y : Space d => y i * y j) ν :=
      (hcoord i).integrable_mul (hcoord j)
    have htwice : Integrable (fun y : Space d => 2 * (y i * y j)) ν := hprod.const_mul 2
    have hadd : Integrable (fun y : Space d => (y i) ^ 2 + 2 * (y i * y j)) ν :=
      (hi i).add htwice
    have hsub : Integrable (fun y : Space d => (y i) ^ 2 - 2 * (y i * y j)) ν :=
      (hi i).sub htwice
    have hplus : (∫ y : Space d, (y i + y j) ^ 2 ∂ν) =
        (∫ y, (y i) ^ 2 ∂ν) + 2 * (∫ y, y i * y j ∂ν) + (∫ y, (y j) ^ 2 ∂ν) := by
      simp_rw [show ∀ a b : ℝ, (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 by intros; ring]
      rw [integral_add hadd (hi j), integral_add (hi i) htwice, integral_const_mul]
    have hminus : (∫ y : Space d, (y i - y j) ^ 2 ∂ν) =
        (∫ y, (y i) ^ 2 ∂ν) - 2 * (∫ y, y i * y j ∂ν) + (∫ y, (y j) ^ 2 ∂ν) := by
      simp_rw [show ∀ a b : ℝ, (a - b) ^ 2 = a ^ 2 - 2 * (a * b) + b ^ 2 by intros; ring]
      rw [integral_add hsub (hi j), integral_sub (hi i) htwice, integral_const_mul]
    rw [hplus, hminus] at hp
    linarith

theorem UnitPoissonCountLaw.truncatedEndpoint_mean_covariance
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (i₀ : Fin d) :
    (∫ y, y ∂truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R) = 0 ∧
    ∀ i j : Fin d,
      cov[fun y : Space d => y i, fun y : Space d => y j;
        truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R] =
      if i = j then ∫ y, (y i₀) ^ 2 ∂truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R else 0 := by
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  have hrot : ∀ T : Space d ≃ₗᵢ[ℝ] Space d,
      (truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R).map T =
        truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R :=
    truncatedEndpointLaw_isometry _ (fun T => by simpa using hProcess.poissonGreedyLaw_isometry hd T 0) m R
  exact ⟨isotropic_mean_zero _ hrot,
    bounded_isotropic_covariance _ hrot (truncatedEndpointLaw_bounded _ m hR) i₀⟩

end Capacity
