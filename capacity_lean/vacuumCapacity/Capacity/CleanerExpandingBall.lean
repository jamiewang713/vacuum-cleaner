import Capacity.BrownianExpandingBall
import Capacity.ExpandingBallMargins
import Capacity.BrownianCleanerCoupling

/-! Transfer of the expanding-ball tail to the actual fresh cleaner law.
The only stochastic comparison premise is the stated Brownian coupling.
Its unconditional failure probability remains explicit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal
namespace Capacity
universe u

theorem measurableSet_late_expanding_return {d : ℕ} (center : Space d)
    (r β : ℝ) (H : ℕ) :
    MeasurableSet {v : Path d | ∃ n : ℕ, ⌊r ^ (5 / 2 : ℝ)⌋₊ < n ∧ n ≤ H ∧
      dist (v n) center ≤ β * (n : ℝ) ^ (2 / 5 : ℝ)} := by
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion (fun n ↦ (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (measurableSet_le
      ((measurable_pi_apply n).dist measurable_const) measurable_const)))

theorem brownian_cleaner_late_expanding_return
    {d : ℕ} (p : Parameters d) (hd : 30 ≤ d) (hr : 1 ≤ p.r)
    {law : Parameters.FreshLaw d} {H a : ℕ} {Cb cb varianceLo varianceHi β : ℝ}
    (hBrownian : BrownianCleanerEstimate.{u} law H p.xi Cb cb varianceLo varianceHi)
    (hCb : 0 ≤ Cb) (hvLo : 0 < varianceLo) (hβ : 0 ≤ β)
    (ha : 1 ≤ a) (haH : a ≤ H) (har : (a : ℝ) ≤ p.r ^ 2)
    (start center : Space d) :
    (law start).real {v | ∃ n : ℕ, ⌊p.r ^ (5 / 2 : ℝ)⌋₊ < n ∧ n ≤ H ∧
      dist (v n) center ≤ β * (n : ℝ) ^ (2 / 5 : ℝ)} ≤
      2 * (2 * (β + 2) / Real.sqrt varianceLo) ^ 30 * p.r ^ (-(5 : ℝ)) +
        Cb * Real.exp (-cb * Real.log (a : ℝ) ^ 2) := by
  obtain ⟨q, hvar, _, hbad⟩ := hBrownian start a ha haH
  let := q.probability
  let E := q.bad H (fun s ↦ ((a : ℝ) + s) ^ (1 / 3 + 5 * p.xi))
  let F : Set q.Ω := {ω | ∃ n : ℕ, ⌊p.r ^ (5 / 2 : ℝ)⌋₊ < n ∧ n ≤ H ∧
    ‖start + q.σ • q.B n ω - center‖ ≤ (β + 2) * (n : ℝ) ^ (2 / 5 : ℝ)}
  let S : Set (Path d) := {v | ∃ n : ℕ, ⌊p.r ^ (5 / 2 : ℝ)⌋₊ < n ∧ n ≤ H ∧
    dist (v n) center ≤ β * (n : ℝ) ^ (2 / 5 : ℝ)}
  have hsub : q.W ⁻¹' S ⊆ F ∪ E := by
    rintro ω ⟨n, hn, hnH, hnear⟩
    by_cases hE : ω ∈ E
    · exact Or.inr hE
    have hclose : dist (q.W ω n) (start + q.σ • q.B n ω) ≤
        ((a : ℝ) + n) ^ (1 / 3 + 5 * p.xi) :=
      le_of_not_gt (fun hh ↦ hE ⟨n, hnH, hh⟩)
    have hnmin : p.r ^ (5 / 2 : ℝ) ≤ (n : ℝ) := by
      have hf := Nat.lt_floor_add_one (p.r ^ (5 / 2 : ℝ))
      have hi : (⌊p.r ^ (5 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    obtain ⟨hα0, hα, _, _⟩ := p.local_exclusion_error_exponents (by omega)
    have herr := (expanding_error_late hr (show (0 : ℝ) ≤ a by positivity)
      hα0 hα (by norm_num : (0 : ℝ) ≤ 1) (by simpa using har) hnmin).2
    have htriangle := dist_triangle (start + q.σ • q.B n ω) (q.W ω n) center
    rw [dist_comm (start + q.σ • q.B n ω) (q.W ω n)] at htriangle
    refine Or.inl ⟨n, hn, hnH, ?_⟩
    rw [← dist_eq_norm]
    nlinarith
  have hσlo : 0 < Real.sqrt varianceLo := Real.sqrt_pos.mpr hvLo
  have hσ : Real.sqrt varianceLo ≤ q.σ := by
    have := q.sigma_pos
    nlinarith [Real.sq_sqrt hvLo.le, Real.sqrt_nonneg varianceLo]
  have hF := euclidean_brownian_expanding_ball_after_radius hd q.gaussian q.mean
    q.covariance q.continuous_paths start center hσlo hσ
    (show 0 ≤ β + 2 by linarith) hr H
  have hEbound : q.μ.real E ≤ Cb * Real.exp (-cb * Real.log (a : ℝ) ^ 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    simpa only [E, Measure.real, ENNReal.toReal_ofReal (mul_nonneg hCb (Real.exp_pos _).le)] using h
  calc
    _ = q.μ.real (q.W ⁻¹' S) :=
      (q.actual_law.measureReal_eq (measurableSet_late_expanding_return center p.r β H)).symm
    _ ≤ q.μ.real (F ∪ E) := ENNReal.toReal_mono (measure_ne_top q.μ _) (measure_mono hsub)
    _ ≤ q.μ.real F + q.μ.real E := measureReal_union_le _ _
    _ ≤ _ := add_le_add hF hEbound

theorem brownian_cleaner_late_expanding_return_strong_scale
    {d : ℕ} (p : Parameters d) (hd : 30 ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    {law : Parameters.FreshLaw d} {H a : ℕ} {Cb cb varianceLo varianceHi β : ℝ}
    (hBrownian : BrownianCleanerEstimate.{u} law H p.xi Cb cb varianceLo varianceHi)
    (hCb : 0 ≤ Cb) (hvLo : 0 < varianceLo) (hβ : 0 ≤ β)
    (ha : 1 ≤ a) (haH : a ≤ H) (har : (a : ℝ) ≤ p.r ^ 2)
    (hcoef : 2 * (2 * (β + 2) / Real.sqrt varianceLo) ^ 30 ≤ Real.exp (d : ℝ))
    (start center : Space d) :
    (law start).real {v | ∃ n : ℕ, ⌊p.r ^ (5 / 2 : ℝ)⌋₊ < n ∧ n ≤ H ∧
      dist (v n) center ≤ β * (n : ℝ) ^ (2 / 5 : ℝ)} ≤
      Real.exp (-(d : ℝ) ^ 3) + Cb * Real.exp (-cb * Real.log (a : ℝ) ^ 2) := by
  have hr : 1 ≤ p.r := (Real.one_le_exp (by positivity)).trans hscale
  exact (brownian_cleaner_late_expanding_return p hd hr hBrownian hCb hvLo hβ
    ha haH har start center).trans
    (add_le_add (inverse_fifth_error_strong_scale (by omega) hscale hcoef) le_rfl)

theorem log_square_error_strong_scale {d : ℕ} (hd : 1 ≤ d) {r a C c : ℝ}
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ r) (ha : r ≤ a)
    (hC : C ≤ Real.exp (d : ℝ)) (hc : 0 < c) (hcd : 2 ≤ c * (d : ℝ)) :
    C * Real.exp (-c * Real.log a ^ 2) ≤ Real.exp (-(d : ℝ) ^ 3) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 < a := ((Real.exp_pos _).trans_le hscale).trans_le ha
  have hl := Real.log_le_log (Real.exp_pos _) (hscale.trans ha)
  rw [Real.log_exp] at hl
  have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 5) hl 2
  have hd13 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hd1 (show 1 ≤ 3 by decide)
  have hd39 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 9 :=
    pow_le_pow_right₀ hd1 (show 3 ≤ 9 by decide)
  have hcost : 2 * (d : ℝ) ^ 3 ≤ c * Real.log a ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hs hc.le
    have h₂ := mul_le_mul_of_nonneg_right hcd (show (0 : ℝ) ≤ (d : ℝ) ^ 9 by positivity)
    nlinarith only [h₁, h₂, hd39]
  calc
    _ ≤ Real.exp (d : ℝ) * Real.exp (-c * Real.log a ^ 2) :=
      mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    _ = Real.exp ((d : ℝ) - c * Real.log a ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- With base time floor(r²), both the return probability and the stated
Brownian coupling error are absorbed uniformly in the final horizon. -/
theorem brownian_cleaner_late_expanding_return_absorbed
    {d : ℕ} (p : Parameters d) (hd : 30 ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    {law : Parameters.FreshLaw d} {H : ℕ} {Cb cb varianceLo varianceHi β : ℝ}
    (hBrownian : BrownianCleanerEstimate.{u} law H p.xi Cb cb varianceLo varianceHi)
    (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hvLo : 0 < varianceLo) (hβ : 0 ≤ β)
    (hH : ⌊p.r ^ 2⌋₊ ≤ H) (hCbD : Cb ≤ Real.exp (d : ℝ)) (hcbD : 2 ≤ cb * (d : ℝ))
    (hcoef : 2 * (2 * (β + 2) / Real.sqrt varianceLo) ^ 30 ≤ Real.exp (d : ℝ))
    (start center : Space d) :
    (law start).real {v | ∃ n : ℕ, ⌊p.r ^ (5 / 2 : ℝ)⌋₊ < n ∧ n ≤ H ∧
      dist (v n) center ≤ β * (n : ℝ) ^ (2 / 5 : ℝ)} ≤
      2 * Real.exp (-(d : ℝ) ^ 3) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hr2 : 2 ≤ p.r := by
    have hp := one_le_pow₀ hd1 (n := 5)
    linarith [Real.add_one_le_exp ((d : ℝ) ^ 5)]
  have ha : 1 ≤ ⌊p.r ^ 2⌋₊ := Nat.le_floor (by norm_num only [Nat.cast_one]; nlinarith)
  have har : (⌊p.r ^ 2⌋₊ : ℝ) ≤ p.r ^ 2 := Nat.floor_le (sq_nonneg _)
  have hrbase : p.r ≤ (⌊p.r ^ 2⌋₊ : ℝ) := by
    have hf := Nat.lt_floor_add_one (p.r ^ 2)
    nlinarith
  have h := brownian_cleaner_late_expanding_return_strong_scale p hd hscale
    hBrownian hCb hvLo hβ ha hH har hcoef start center
  have herr := log_square_error_strong_scale (by omega : 1 ≤ d) hscale hrbase hCbD hcb hcbD
  linarith

end Capacity
