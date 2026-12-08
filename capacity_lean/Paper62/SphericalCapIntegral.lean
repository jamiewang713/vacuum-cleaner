import Paper62.CutoffIsotropy
import Paper62.MaximalMoment

/-! Integrating the far-cap estimate over the first of the independent directions. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Paper62

theorem uniformDirection_cap {d : ℕ} (hd : 2 ≤ d) (x : Space d) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    uniformDirection d {θ | r • θ.1 ∈ closedBall x s} ≤ ENNReal.ofReal ((2*s/r)^(d-1)) := by
  have h := far_spherical_cap hd x hr hs
  have hm := (uniformDirection_probability (d := d) (by omega)).measure_univ
  rw [uniformDirection, Measure.smul_apply, smul_eq_mul] at hm ⊢
  exact (mul_le_mul_right h _).trans_eq (by rw [mul_left_comm, hm, mul_one])

/-- A weighted inverse-distance bound holds uniformly over translations of
a sphere. The pointwise product hypothesis allows arbitrary finite values at distance zero. -/
theorem uniformDirection_integral_of_mul_dist_le {d : ℕ} (hd : 3 ≤ d) (x : Space d)
    {r L : ℝ} (hr : 0 < r) (hL : 0 < L) (f : sphere (0 : Space d) 1 → ℝ)
    (hf : Measurable f) (hf₀ : ∀ θ, 0 ≤ f θ)
    (hprod : ∀ θ, f θ * dist (r • θ.1) x ≤ L) :
    ∫⁻ θ, ENNReal.ofReal (f θ) ∂uniformDirection d ≤ ENNReal.ofReal (4*L/r) := by
  let := uniformDirection_probability (d := d) (by omega)
  let g := fun θ => (r/(2*L)) * f θ
  have hg := moment_of_inverseSquare_tail (uniformDirection d) g
    (measurable_const.mul hf) (fun θ => mul_nonneg (by positivity) (hf₀ θ)) (by
      intro t ht
      have ht₀ : 0 < t := by linarith
      have hh : {θ | t < g θ} ⊆ {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ closedBall x (r/(2*t))} := by
        intro θ hθ
        change t < r/(2*L) * f θ at hθ
        have hf' : t * (2*L) < r * f θ := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hθ
          exact hθ
        change dist (r • θ.1) x ≤ r/(2*t)
        rw [le_div_iff₀ (by positivity)]
        apply (mul_le_mul_iff_right₀ hL).mp
        nlinarith only [mul_nonneg (sub_nonneg.mpr hf'.le) (dist_nonneg (x := r • θ.1) (y := x)),
          mul_nonneg hr.le (sub_nonneg.mpr (hprod θ))]
      apply ((measure_mono hh).trans (uniformDirection_cap (by omega) x hr (by positivity))).trans
      apply ENNReal.ofReal_le_ofReal
      have he : 2 * (r/(2*t))/r = t⁻¹ := by field_simp
      rw [he, Real.rpow_neg ht₀.le, Real.rpow_two, ← inv_pow]
      apply pow_le_pow_of_le_one (inv_nonneg.mpr ht₀.le) (inv_le_one_of_one_le₀ ht.le)
      omega)
  have he (θ) : f θ = (2*L/r) * g θ := by dsimp [g]; field_simp
  calc
    _ = ∫⁻ θ, ENNReal.ofReal (2*L/r) * ENNReal.ofReal (g θ) ∂uniformDirection d := by
      apply lintegral_congr
      intro θ
      rw [← ENNReal.ofReal_mul (by positivity), ← he]
    _ = _ * ∫⁻ θ, ENNReal.ofReal (g θ) ∂uniformDirection d :=
      lintegral_const_mul _ ((measurable_const.mul hf).ennreal_ofReal)
    _ ≤ ENNReal.ofReal (2*L/r) * 2 := mul_le_mul_right hg _
    _ = ENNReal.ofReal (4*L/r) := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity)]; ring_nf

end Capacity.Paper62
