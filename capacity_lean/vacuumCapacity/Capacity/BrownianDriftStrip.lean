import Capacity.BrownianEndpointTilt
import Capacity.BrownianStripEntrance

/-! A quantitative strip entrance bound with bounded constant drift,
derived from the endpoint change of measure. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- On the strip event the endpoint density is bounded uniformly for
bounded drift and bounded time. -/
theorem brownian_endpoint_tilt_strip_compare
    (hB : IsPreBrownianReal B P) {a x M : ℝ} {T hi : ℝ≥0}
    (ha : |a| ≤ M) (hx : 0 < x) (hx34 : x ≤ 3 / 4) (hT : T ≤ hi) :
    (P.tilted (fun ω ↦ a * B T ω)).real
      (brownianStripEvent (fun s ω ↦ B s ω - a * (min s T : ℝ≥0)) x T) ≤
      Real.exp (3 * M + M ^ 2 * hi / 2) *
        P.real (brownianStripEvent (fun s ω ↦ B s ω - a * (min s T : ℝ≥0)) x T) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  apply tilted_probability_le _ _ (Real.exp_pos _).le
  intro ω hω
  have hend := hω.2
  change x + (B T ω - a * (min T T : ℝ≥0)) ∈ Icc 2 3 at hend
  simp only [min_self] at hend
  have hc : |B T ω - a * T| ≤ 3 := abs_le.mpr ⟨by linarith [hend.1], by linarith [hend.2]⟩
  have hnum : (∫ z, Real.exp (a * B T z) ∂P) = Real.exp ((T : ℝ) * a ^ 2 / 2) := by
    simpa [mgf] using mgf_gaussianReal (hB.hasLaw_eval T).map_eq a
  rw [hnum, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hprod : a * (B T ω - a * T) ≤ M * 3 :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul ha hc (abs_nonneg _) hM))
  have ha2 : a ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  have ht : (T : ℝ) ≤ hi := hT
  have hsq : a ^ 2 * (T : ℝ) ≤ M ^ 2 * hi :=
    mul_le_mul ha2 ht T.coe_nonneg (sq_nonneg M)
  nlinarith

universe u

/-- The near-boundary strip probability remains linear in the starting
distance for every bounded constant drift. The constant is uniform over
the probability space and process; no drifted-law premise is needed. -/
theorem brownian_drift_strip_entrance_uniform
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlohi : lo ≤ hi) (M : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type u} [MeasurableSpace Ω]
      {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ},
      IsBrownianReal B P → (∀ t, Measurable (B t)) →
      ∀ {a : ℝ}, |a| ≤ M → ∀ {x : ℝ}, 0 < x → x ≤ 3 / 4 →
      ∀ {T : ℝ≥0}, lo ≤ T → T ≤ hi →
        c * x ≤ P.real (brownianStripEvent (fun s ω ↦ B s ω - a * s) x T) := by
  obtain ⟨c₀, hc₀, hstrip⟩ := brownian_strip_entrance_uniform hlo hlohi
  let D := 3 * M + M ^ 2 * (hi : ℝ) / 2
  refine ⟨Real.exp (-D) * c₀, mul_pos (Real.exp_pos _) hc₀, ?_⟩
  intro Ω mΩ P B hB hBm a ha x hx hx34 T hloT hThi
  let Q := P.tilted (fun ω ↦ a * B T ω)
  let C : ℝ≥0 → Ω → ℝ := fun s ω ↦ B s ω - a * (min s T : ℝ≥0)
  have hC : IsBrownianReal C Q := brownian_endpoint_tilt hB a T
  have hCm s : Measurable (C s) := (hBm s).sub_const _
  have hlow := hstrip hC hCm hx hx34 hloT hThi
  have hupp := brownian_endpoint_tilt_strip_compare hB.toIsPreBrownianReal ha hx hx34 hThi
  have hbound : c₀ * x ≤ Real.exp D * P.real (brownianStripEvent C x T) := hlow.trans hupp
  have heq : brownianStripEvent C x T =
      brownianStripEvent (fun s ω ↦ B s ω - a * s) x T := by
    ext ω
    constructor <;> intro h <;> constructor
    · intro s hs
      simpa only [C, min_eq_left hs.2] using h.1 s hs
    · simpa [C] using h.2
    · intro s hs
      simpa only [C, min_eq_left hs.2] using h.1 s hs
    · simpa [C] using h.2
  calc
    (Real.exp (-D) * c₀) * x = Real.exp (-D) * (c₀ * x) := by ring
    _ ≤ Real.exp (-D) * (Real.exp D * P.real (brownianStripEvent C x T)) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = P.real (brownianStripEvent C x T) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ = _ := congrArg P.real heq

end Capacity
