import Capacity.BrownianMartingale
import Capacity.BrownianIntervalExit

/-! Quantitative bounded-time interval exit estimates. The moments are
derived from Brownian martingales and bounded optional stopping. No exit
probability or mean exit time is a hypothesis. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace Capacity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The first two moments at a bounded Brownian stopping time. -/
theorem brownian_bounded_stopping_moments
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (brownianFiltration hBm)
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (N : ℕ) (hbound : ∀ ω, τ ω ≤ (N : ℝ≥0)) :
    Integrable (fun ω ↦ (τ ω : ℝ)) P ∧
    Integrable (fun ω ↦ B (τ ω) ω) P ∧
    Integrable (fun ω ↦ (B (τ ω) ω) ^ 2) P ∧
    (∫ ω, B (τ ω) ω ∂P) = 0 ∧
    (∫ ω, (B (τ ω) ω) ^ 2 ∂P) = ∫ ω, (τ ω : ℝ) ∂P := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hτm : Measurable τ := measurable_of_Iic fun t ↦ by
    have h := (brownianFiltration hBm).le t _ (hτ t)
    change MeasurableSet {ω | τ ω ≤ t}
    simpa only [WithTop.coe_le_coe] using h
  have hτi : Integrable (fun ω ↦ (τ ω : ℝ)) P := by
    apply Integrable.of_bound
      (NNReal.continuous_coe.measurable.comp hτm).aestronglyMeasurable N
    exact ae_of_all _ fun ω ↦ by
      change ‖(τ ω : ℝ)‖ ≤ (N : ℝ)
      rw [Real.norm_of_nonneg (τ ω).coe_nonneg]
      exact_mod_cast hbound ω
  obtain ⟨hBi, hmean⟩ := continuous_martingale_bounded_optional
    (brownian_isMartingale hB.toIsPreBrownianReal hBm) hB.cont τ hτ N hbound
  have hcont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ (B t ω) ^ 2 - (t : ℝ)) :=
    hB.cont.mono fun ω hω ↦ (hω.pow 2).sub NNReal.continuous_coe
  obtain ⟨hQi, hsecond⟩ := continuous_martingale_bounded_optional
    (brownian_square_sub_time_isMartingale hB.toIsPreBrownianReal hBm)
    hcont τ hτ N hbound
  have hsqi : Integrable (fun ω ↦ (B (τ ω) ω) ^ 2) P := by
    have h := hQi.add hτi
    change Integrable (fun ω ↦ ((B (τ ω) ω) ^ 2 - (τ ω : ℝ)) + (τ ω : ℝ)) P at h
    simpa only [sub_add_cancel] using h
  have hz : (∫ ω, B 0 ω ∂P) = 0 := hB.toIsPreBrownianReal.integral_eval 0
  have hzq : (∫ ω, (B 0 ω) ^ 2 - ((0 : ℝ≥0) : ℝ) ∂P) = 0 := by
    simpa only [NNReal.coe_zero, sub_zero] using
      brownian_integral_sq hB.toIsPreBrownianReal 0
  rw [integral_sub hsqi hτi, hzq] at hsecond
  exact ⟨hτi, hBi, hsqi, hmean.trans hz, sub_eq_zero.mp hsecond⟩

/-- The capped exit is measurable in the ambient probability space. -/
theorem brownianIntervalExit_measurable
    (hBm : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (fun t ↦ B t ω))
    (x b : ℝ) (T : ℝ≥0) : Measurable (brownianIntervalExit B x b T) :=
  measurable_of_Iic fun t ↦
    brownianPast_le hBm t _ (brownianIntervalExit_stopping hcont x b T t)

/-- For a continuous Brownian version, the stopped mean is the starting
point and the mean capped exit time is at most `x * (b - x)`. -/
theorem brownian_interval_exit_mean_bound
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω))
    {x b : ℝ} (hx : 0 < x) (hxb : x < b) (T : ℝ≥0) :
    (∫ ω, x + B (brownianIntervalExit B x b T ω) ω ∂P) = x ∧
    (∫ ω, (brownianIntervalExit B x b T ω : ℝ) ∂P) ≤ x * (b - x) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let τ := brownianIntervalExit B x b T
  have hτ : IsStoppingTime (brownianFiltration hBm)
      (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet[brownianPast B t]
      {ω | (brownianIntervalExit B x b T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    simpa only [WithTop.coe_le_coe] using brownianIntervalExit_stopping hcont x b T t
  obtain ⟨hτi, hBi, hsqi, hm, hsq⟩ := brownian_bounded_stopping_moments
    hB hBm τ hτ ⌈T⌉₊ (fun ω ↦ (brownianIntervalExit_le x b T ω).trans (Nat.le_ceil T))
  have hXi : Integrable (fun ω ↦ x + B (τ ω) ω) P := (integrable_const x).add hBi
  have hmean : (∫ ω, x + B (τ ω) ω ∂P) = x := by
    rw [integral_add (integrable_const x) hBi, integral_const, probReal_univ, one_smul, hm,
      add_zero]
  refine ⟨hmean, ?_⟩
  have hpoly : (fun ω ↦ (x + B (τ ω) ω) * (b - (x + B (τ ω) ω))) =
      (fun ω ↦ x * (b - x) + (b - 2 * x) * B (τ ω) ω - (B (τ ω) ω) ^ 2) := by
    funext ω
    ring
  have hnonneg : 0 ≤ ∫ ω, (x + B (τ ω) ω) * (b - (x + B (τ ω) ω)) ∂P := by
    apply integral_nonneg_of_ae
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hzero
    have hstart : x + B 0 ω ∈ Ioo 0 b := by simpa only [hzero, add_zero] using ⟨hx, hxb⟩
    have hc := brownianIntervalExit_terminal_mem_Icc hcont x b T ω hstart
    exact mul_nonneg hc.1 (sub_nonneg.mpr hc.2)
  have hlin : Integrable (fun ω ↦ x * (b - x) + (b - 2 * x) * B (τ ω) ω) P :=
    (integrable_const (x * (b - x))).add (hBi.const_mul (b - 2 * x))
  rw [hpoly, integral_sub hlin hsqi,
    integral_add (integrable_const (x * (b - x))) (hBi.const_mul (b - 2 * x)), integral_const,
    probReal_univ, one_smul, integral_const_mul, hm, mul_zero, add_zero, hsq] at hnonneg
  linarith

/-- A quantitative short-time upper-exit estimate. The event means that
the actual capped exit lands at the upper boundary; it is not an assumed
access event. The bound is useful when `b^2` is small relative to `T`. -/
theorem brownian_interval_upper_exit_lower
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω))
    {x b : ℝ} (hx : 0 < x) (hxb : x < b) {T : ℝ≥0} (hT : 0 < T) :
    x / b - b * x / (T : ℝ) ≤
      P.real {ω | x + B (brownianIntervalExit B x b T ω) ω = b} := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hb : 0 < b := hx.trans hxb
  have hTr : (0 : ℝ) < T := hT
  let τ := brownianIntervalExit B x b T
  let X : Ω → ℝ := fun ω ↦ x + B (τ ω) ω
  let U : Set Ω := {ω | X ω = b}
  have hτm := brownianIntervalExit_measurable hBm hcont x b T
  have hXm : Measurable X := measurable_const.add
    ((measurable_uncurry_of_continuous_of_measurable hcont hBm).comp
      (hτm.prodMk measurable_id))
  have hU : MeasurableSet U := measurableSet_eq_fun hXm measurable_const
  have hτ : IsStoppingTime (brownianFiltration hBm)
      (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet[brownianPast B t]
      {ω | (brownianIntervalExit B x b T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    simpa only [WithTop.coe_le_coe] using brownianIntervalExit_stopping hcont x b T t
  obtain ⟨hτi, hBi, _, _, _⟩ := brownian_bounded_stopping_moments
    hB hBm τ hτ ⌈T⌉₊ (fun ω ↦ (brownianIntervalExit_le x b T ω).trans (Nat.le_ceil T))
  have hXi : Integrable X P := (integrable_const x).add hBi
  have hUi : Integrable (U.indicator (fun _ : Ω ↦ (1 : ℝ))) P :=
    (integrable_const 1).indicator hU
  have hgeom : ∀ᵐ ω ∂P, X ω / b ≤ U.indicator (fun _ ↦ (1 : ℝ)) ω + (τ ω : ℝ) / T := by
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hzero
    have hstart : x + B 0 ω ∈ Ioo 0 b := by simpa only [hzero, add_zero] using ⟨hx, hxb⟩
    have hc := brownianIntervalExit_terminal_mem_Icc hcont x b T ω hstart
    have htime : (0 : ℝ) ≤ (τ ω : ℝ) / T := div_nonneg (τ ω).coe_nonneg hTr.le
    by_cases hu : ω ∈ U
    · have heq : X ω = b := hu
      simp only [indicator_of_mem hu, heq, div_self hb.ne']
      linarith
    · rw [indicator_of_notMem hu, zero_add]
      by_cases hlt : τ ω < T
      · obtain hz | hb' := brownianIntervalExit_terminal_boundary hcont x b T ω hstart hlt
        · change X ω = 0 at hz
          simpa only [hz, zero_div] using htime
        · exact (hu hb').elim
      · have heq : τ ω = T := le_antisymm (brownianIntervalExit_le x b T ω) (le_of_not_gt hlt)
        rw [heq, div_self hTr.ne']
        exact (div_le_one hb).mpr hc.2
  have hi := integral_mono_ae (hXi.div_const b) (hUi.add (hτi.div_const T)) hgeom
  change (∫ ω, X ω / b ∂P) ≤
    ∫ ω, U.indicator (fun _ ↦ (1 : ℝ)) ω + (τ ω : ℝ) / T ∂P at hi
  obtain ⟨hm, htime⟩ := brownian_interval_exit_mean_bound hB hBm hcont hx hxb T
  change (∫ ω, X ω ∂P) = x at hm
  change (∫ ω, (τ ω : ℝ) ∂P) ≤ x * (b - x) at htime
  rw [integral_div, hm, integral_add hUi (hτi.div_const T),
    integral_indicator_const 1 hU, smul_eq_mul, mul_one, integral_div] at hi
  have hsmall : (∫ ω, (τ ω : ℝ) ∂P) / (T : ℝ) ≤ b * x / T := by
    apply div_le_div_of_nonneg_right _ hTr.le
    nlinarith [sq_nonneg x]
  change x / b - b * x / (T : ℝ) ≤ P.real U
  linarith

/-- The upper-exit estimate for the original Brownian process. Continuity
is required only almost surely, as in Mathlib's Brownian predicate. -/
theorem brownian_interval_upper_exit_lower_ae
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {x b : ℝ} (hx : 0 < x) (hxb : x < b) {T : ℝ≥0} (hT : 0 < T) :
    x / b - b * x / (T : ℝ) ≤
      P.real {ω | x + B (brownianIntervalExit B x b T ω) ω = b} := by
  obtain ⟨C, hC, hCm, hCc, heq⟩ := brownian_continuous_version hB hBm
  have h := brownian_interval_upper_exit_lower hC hCm hCc hx hxb hT
  have hevents : {ω | x + C (brownianIntervalExit C x b T ω) ω = b} =ᵐ[P]
      {ω | x + B (brownianIntervalExit B x b T ω) ω = b} := by
    filter_upwards [heq] with ω hω
    have hτ := brownianIntervalExit_congr x b T ω hω
    change (x + C (brownianIntervalExit C x b T ω) ω = b) =
      (x + B (brownianIntervalExit B x b T ω) ω = b)
    rw [hτ, hω]
  exact h.trans_eq (measureReal_congr hevents)

/-- The exact near-boundary estimate used in the annular Brownian block:
if `8*b^2 ≤ T`, reaching the upper endpoint by the cap has probability at
least `7*x/(8*b)`. No stopping identity is assumed. -/
theorem brownian_interval_upper_exit_seven_eighths
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {x b : ℝ} (hx : 0 < x) (hxb : x < b) {T : ℝ≥0}
    (hscale : 8 * b ^ 2 ≤ (T : ℝ)) :
    7 * x / (8 * b) ≤
      P.real {ω | x + B (brownianIntervalExit B x b T ω) ω = b} := by
  have hb : 0 < b := hx.trans hxb
  have hTr : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hscale
  have hfrac : b * x / (T : ℝ) ≤ x / (8 * b) := by
    apply (div_le_div_iff₀ hTr (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hscale hx.le]
  calc
    7 * x / (8 * b) = x / b - x / (8 * b) := by field_simp; ring
    _ ≤ x / b - b * x / (T : ℝ) := sub_le_sub_left hfrac _
    _ ≤ _ := brownian_interval_upper_exit_lower_ae hB hBm hx hxb hTr

end Capacity
