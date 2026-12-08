import Capacity.BrownianRestart
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The two Brownian martingales used to compute interval exit probabilities
and mean exit times. Their conditional moment identities are derived from
the Gaussian increment laws, not assumed. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace Capacity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def brownianFiltration (hBm : ∀ t, Measurable (B t)) : Filtration ℝ≥0 mΩ where
  seq := brownianPast B
  mono' := fun _ _ h ↦ brownianPast_mono h
  le' := brownianPast_le hBm

omit mΩ in
private theorem measurable_brownian_past (t : ℝ≥0) :
    @Measurable Ω ℝ (brownianPast B t) _ (B t) := by
  have hp : @Measurable Ω (Iic t → ℝ) (brownianPast B t) _
      (fun ω s ↦ B s ω) := comap_measurable _
  exact (measurable_pi_apply (⟨t, by simp⟩ : Iic t)).comp hp

private theorem brownian_condExp_increment
    (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (s u : ℝ≥0) (f : ℝ → ℝ) (hf : Measurable f) :
    P[fun ω ↦ f (B (s + u) ω - B s ω) | brownianPast B s] =ᵐ[P]
      fun _ ↦ ∫ ω, f (B u ω) ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hi := (hB.indepFun_shift s).comp (measurable_pi_apply u) measurable_id
  have hi' := (IndepFun_iff_Indep _ _ _).mp hi
  have hc := condExp_indep_eq ((hBm (s + u)).sub (hBm s)).comap_le
    (brownianPast_le hBm s)
    (hf.comp (comap_measurable (fun ω ↦ B (s + u) ω - B s ω))).stronglyMeasurable hi'
  have heq : (∫ ω, f (B (s + u) ω - B s ω) ∂P) = ∫ ω, f (B u ω) ∂P :=
    (((hB.shift s).hasLaw_eval u).integral_comp hf.aestronglyMeasurable).trans
      ((hB.hasLaw_eval u).integral_comp hf.aestronglyMeasurable).symm
  dsimp only [Function.comp_def] at hc
  rw [heq] at hc
  exact hc

/-- The mean-square identity follows directly from Brownian covariance. -/
theorem brownian_integral_sq (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    (∫ ω, (B t ω) ^ 2 ∂P) = t := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h := hB.covariance_eval t t
  rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two,
    hB.integral_eval, zero_mul, sub_zero, min_self] at h
  simpa only [pow_two, Pi.mul_apply] using h

/-- Brownian motion is a martingale for its raw past. -/
theorem brownian_isMartingale (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) :
    Martingale B (brownianFiltration hBm) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine ⟨fun t ↦ (measurable_brownian_past t).stronglyMeasurable, ?_⟩
  intro s t hst
  have hc := brownian_condExp_increment hB hBm s (t - s) id measurable_id
  simp only [id_eq, add_tsub_cancel_of_le hst, hB.integral_eval] at hc
  have ha := condExp_add ((hB.integrable_eval t).sub (hB.integrable_eval s))
    (hB.integrable_eval s) (brownianPast B s)
  have hb := condExp_of_stronglyMeasurable (brownianPast_le hBm s)
    (measurable_brownian_past s).stronglyMeasurable (hB.integrable_eval s)
  have heq : (B t - B s) + B s = B t := sub_add_cancel _ _
  rw [heq, hb] at ha
  filter_upwards [ha, hc] with ω hω hω'
  change P[B t - B s | brownianPast B s] ω = 0 at hω'
  change P[B t | brownianPast B s] ω = B s ω
  dsimp only [Pi.add_apply] at hω
  rw [hω'] at hω
  simpa only [zero_add] using hω

/-- The centered square of Brownian motion is a martingale for the raw
past. This is the identity that will give the mean interval exit time. -/
theorem brownian_square_sub_time_isMartingale (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) :
    Martingale (fun t ω ↦ (B t ω) ^ 2 - (t : ℝ)) (brownianFiltration hBm) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hLp t := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  refine ⟨fun t ↦ ((measurable_brownian_past t).pow_const 2 |>.sub measurable_const).stronglyMeasurable, ?_⟩
  intro s t hst
  let D := B t - B s
  let S : Ω → ℝ := fun ω ↦ (B s ω) ^ 2
  let X := B s * D
  let Q : Ω → ℝ := fun ω ↦ (D ω) ^ 2
  have hDi : Integrable D P := (hB.integrable_eval t).sub (hB.integrable_eval s)
  have hSi : Integrable S P := (hLp s).integrable_sq
  have hXi : Integrable X P := (hLp s).integrable_mul ((hLp t).sub (hLp s))
  have hQi : Integrable Q P := ((hLp t).sub (hLp s)).integrable_sq
  have hcd : P[D | brownianPast B s] =ᵐ[P] fun _ ↦ 0 := by
    change P[fun ω ↦ B t ω - B s ω | brownianPast B s] =ᵐ[P] fun _ ↦ 0
    simpa only [id_eq, add_tsub_cancel_of_le hst, hB.integral_eval]
      using brownian_condExp_increment hB hBm s (t - s) id measurable_id
  have hcq : P[Q | brownianPast B s] =ᵐ[P] fun _ ↦ ((t - s : ℝ≥0) : ℝ) := by
    have hc := brownian_condExp_increment hB hBm s (t - s) (fun x ↦ x ^ 2) (by fun_prop)
    change P[fun ω ↦ (B (s + (t - s)) ω - B s ω) ^ 2 | brownianPast B s] =ᵐ[P]
      fun _ ↦ ∫ ω, (B (t - s) ω) ^ 2 ∂P at hc
    rw [brownian_integral_sq hB] at hc
    simpa only [Q, D, Pi.sub_apply, add_tsub_cancel_of_le hst] using hc
  have hcx : P[X | brownianPast B s] =ᵐ[P] fun _ ↦ 0 := by
    have hx := condExp_mul_of_stronglyMeasurable_left
      (measurable_brownian_past s).stronglyMeasurable hXi hDi
    filter_upwards [hx, hcd] with ω hω hd
    change P[X | brownianPast B s] ω = B s ω * P[D | brownianPast B s] ω at hω
    rw [hd, mul_zero] at hω
    exact hω
  have hcs : P[S | brownianPast B s] = S := condExp_of_stronglyMeasurable
    (brownianPast_le hBm s) ((measurable_brownian_past s).pow_const 2).stronglyMeasurable hSi
  have hsum1 := condExp_add hSi hXi (brownianPast B s)
  have hsum2 := condExp_add (hSi.add hXi) hXi (brownianPast B s)
  have hsum3 := condExp_add ((hSi.add hXi).add hXi) hQi (brownianPast B s)
  have heq : S + X + X + Q = (fun ω ↦ (B t ω) ^ 2) := by
    funext ω
    dsimp [S, X, Q, D]
    ring
  rw [heq] at hsum3
  have hcsub := condExp_sub (hLp t).integrable_sq (integrable_const (t : ℝ))
    (brownianPast B s)
  rw [condExp_const (brownianPast_le hBm s)] at hcsub
  filter_upwards [hsum1, hsum2, hsum3, hcx, hcq, hcsub] with ω h1 h2 h3 hx hq hsub
  change P[fun ω ↦ (B t ω) ^ 2 - (t : ℝ) | brownianPast B s] ω = (B s ω) ^ 2 - (s : ℝ)
  change P[fun ω ↦ (B t ω) ^ 2 - (t : ℝ) | brownianPast B s] ω =
    P[fun ω ↦ (B t ω) ^ 2 | brownianPast B s] ω - (t : ℝ) at hsub
  dsimp only [Pi.add_apply] at h1 h2 h3
  rw [hcs, hx, add_zero] at h1
  rw [h1, hx, add_zero] at h2
  rw [h2, hq] at h3
  rw [h3, NNReal.coe_sub hst] at hsub
  dsimp only [S] at hsub
  linarith

end Capacity
