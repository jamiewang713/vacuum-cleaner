import Capacity.BrownianFamilyMaximal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Connection to ordinary Euclidean Brownian motion. The hypotheses
are its centered Gaussian law, covariance min(s,t) times the identity,
and almost-sure path continuity. No independence or maximal estimate is
an extra hypothesis. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {V : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

/-- Extract the full coordinate Brownian law from the usual Euclidean
Gaussian Brownian data. Joint coordinate Gaussianity is derived. -/
theorem brownian_family_of_euclidean
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) :
    IsBrownianFamily (fun i t ω ↦ V t ω i) P where
  gaussian := by
    classical
    apply hG.of_isGaussianProcess
    intro q
    refine ⟨{q.2}, (EuclideanSpace.proj q.1).comp
      (ContinuousLinearMap.proj (⟨q.2, by simp⟩ : ({q.2} : Finset ℝ≥0))), ?_⟩
    intro ω
    rfl
  mean i t := by
    change (∫ ω, (EuclideanSpace.proj i) (V t ω) ∂P) = 0
    rw [(EuclideanSpace.proj i).integral_comp_comm (hG.hasGaussianLaw_eval t).integrable,
      hmean, map_zero]
  covariance := hcov
  cont i := hcont.mono fun ω hω ↦ (EuclideanSpace.proj i).continuous.comp hω

/-- The dimension-sharp maximal bound for the actual Euclidean norm.
The time interval is continuous and includes both endpoints. -/
theorem euclidean_brownian_maximal_bound
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (hVm : ∀ t, Measurable (V t)) (T : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    P.real {ω | ∃ s ∈ Icc 0 T, u ≤ ‖V s ω‖} ≤ Fintype.card ι * (T : ℝ) / u ^ 2 := by
  have hB := brownian_family_of_euclidean hG hmean hcov hcont
  have hBm i t : Measurable (fun ω ↦ V t ω i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp (hVm t)
  have heq : {ω | ∃ s ∈ Icc 0 T, u ≤ ‖V s ω‖} =
      brownianFamilySquareMaxEvent (fun i t ω ↦ V t ω i) T (u ^ 2) := by
    ext ω
    change (∃ s ∈ Icc 0 T, u ≤ ‖V s ω‖) ↔ (∃ s ∈ Icc 0 T, u ^ 2 ≤ ∑ i, (V s ω i) ^ 2)
    simp only [← EuclideanSpace.real_norm_sq_eq]
    exact exists_congr fun s ↦ and_congr_right fun _ ↦ (sq_le_sq₀ hu.le (norm_nonneg _)).symm
  rw [heq]
  exact brownian_family_square_maximal_bound_ae hB hBm T (sq_pos_of_pos hu)

end Capacity
