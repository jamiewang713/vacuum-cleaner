import Capacity.BrownianEuclideanMaximal
import Capacity.BrownianFamilyShift

/-! Deterministic Euclidean Brownian blocks: their law, information sets,
and independence follow from the existing Gaussian Brownian data. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

@[instance_reducible]
def euclideanBrownianPast (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) : MeasurableSpace Ω := brownianFamilyPast (fun i s ω ↦ V s ω i) t

@[instance_reducible]
def euclideanBrownianFuture (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (q : Fin d × ℝ≥0) ↦ (V (t + q.2) ω - V t ω) q.1) inferInstance

omit mΩ in
theorem euclideanBrownianPast_eval {s t : ℝ≥0} (hst : s ≤ t) :
    @Measurable Ω (EuclideanSpace ℝ (Fin d)) (euclideanBrownianPast V t) _ (V s) := by
  let : MeasurableSpace Ω := euclideanBrownianPast V t
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
    (measurable_pi_lambda _ fun i ↦ brownianFamilyPast_eval hst i)

omit mΩ in
theorem euclideanBrownianFuture_eval (t s : ℝ≥0) :
    @Measurable Ω (EuclideanSpace ℝ (Fin d)) (euclideanBrownianFuture V t) _
      (fun ω ↦ V (t + s) ω - V t ω) := by
  let : MeasurableSpace Ω := euclideanBrownianFuture V t
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
    (measurable_pi_lambda _ fun i ↦ (measurable_pi_apply (i, s)).comp
      (comap_measurable (fun ω (q : Fin d × ℝ≥0) ↦ (V (t + q.2) ω - V t ω) q.1)))

theorem euclidean_brownian_shift_data
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) (hVm : ∀ t, Measurable (V t))
    (t₀ : ℝ≥0) :
    let U := fun s ω ↦ V (t₀ + s) ω - V t₀ ω
    IsGaussianProcess U P ∧ (∀ t, (∫ ω, U t ω ∂P) = 0) ∧
      (∀ i j s t, cov[fun ω ↦ U s ω i, fun ω ↦ U t ω j; P] =
        if i = j then (min s t : ℝ≥0) else 0) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω)) ∧ (∀ t, Measurable (U t)) := by
  dsimp only
  refine ⟨hG.shift t₀, ?_, ?_, ?_, fun t ↦ (hVm _).sub (hVm _)⟩
  · intro t
    rw [integral_sub (hG.hasGaussianLaw_eval _).integrable (hG.hasGaussianLaw_eval _).integrable,
      hmean, hmean, sub_self]
  · exact (brownian_family_of_euclidean hG hmean hcov hcont).shift t₀ |>.covariance
  · filter_upwards [hcont] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const

theorem euclidean_brownian_past_future_product
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) (t : ℝ≥0)
    {A E : Set Ω} (hA : MeasurableSet[euclideanBrownianPast V t] A)
    (hE : MeasurableSet[euclideanBrownianFuture V t] E) :
    P.real (A ∩ E) = P.real A * P.real E := by
  have h := ((brownian_family_of_euclidean hG hmean hcov hcont).indep_future_past t).meas_inter hE hA
  rw [inter_comm]
  change (P (E ∩ A)).toReal = _
  rw [h, ENNReal.toReal_mul, mul_comm]
  rfl

end Capacity
