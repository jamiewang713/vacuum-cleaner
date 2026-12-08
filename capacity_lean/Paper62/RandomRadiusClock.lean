import Paper62.BrownianBallTail
import Mathlib.MeasureTheory.Integral.Prod

/-! The exit clock for an independently sampled radius in Section 2.3. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Capacity.Paper62

variable {d : ℕ} {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {B : ℝ≥0 → Ω → Space d} {P : Measure Ω} {ν : Measure A}

theorem measurable_random_exit (hm : ∀ t, Measurable (B t))
    (hc : ∀ w, Continuous (fun t => B t w)) {R : A → ℝ} (hR : Measurable R) :
    Measurable (fun z : A × Ω => brownianBallExit B (R z.1) z.2) := by
  classical
  let C (t : ℝ≥0) (z : A × Ω) := (R z.1)⁻¹ • B t z.2
  have hC := brownianBallExit_measurable (B := C)
    (fun t => (hR.comp measurable_fst).inv.smul ((hm t).comp measurable_snd))
    (fun z => by
      change Continuous (fun t => (R z.1)⁻¹ • B t z.2)
      exact (continuous_const (y := (R z.1)⁻¹)).smul (hc z.2)) 1
  have h (z : A × Ω) : brownianBallExit B (R z.1) z.2 =
      if R z.1 = 0 then 0 else brownianBallExit C 1 z := by
    split_ifs with hz
    · rw [hz]
      exact le_antisymm (hittingAfter_le_of_mem (i := (0 : ℝ≥0)) le_rfl
        (by simp : ‖B 0 z.2‖^2 ∈ Ici ((d : ℝ)*0^2))) bot_le
    · have he (t : ℝ≥0) : (‖B t z.2‖^2 ∈ Ici (d*(R z.1)^2)) ↔ (‖C t z‖^2 ∈ Ici (d*(1 : ℝ)^2)) := by
        simp only [C,mem_Ici,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,one_pow,mul_one]
        have hp := sq_pos_of_ne_zero hz
        rw [mul_comm ((R z.1)^2)⁻¹,← div_eq_mul_inv,le_div_iff₀ hp]
      let H (S : ℝ≥0 → Prop) : ℝ≥0∞ := if ∃ j, 0 ≤ j ∧ S j then ↑(sInf {j : ℝ≥0 | 0 ≤ j ∧ S j}) else ⊤
      exact congrArg H (funext fun t => propext (he t))
  rw [funext h]
  exact Measurable.ite (measurableSet_eq_fun (hR.comp measurable_fst) measurable_const) measurable_const hC

private theorem exit_moment_formula {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (f : Ξ → ℝ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (.ofReal p) μ = (∫⁻ z, ‖f z‖ₑ^p ∂μ)^(1/p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]

/-- Average the deterministic-radius exit clock over an independent draw.
Its mean is the second radial moment. The bound uses the full 2p moment
of the radius for every real p ≥ 2. -/
theorem independent_radius_exit_clock (hB : StandardBrownianMotion B P) (hd : 0 < d)
    [IsProbabilityMeasure ν] (R : A → ℝ) (hR : Measurable R) (hr : ∀ x, 0 ≤ R x)
    (h₂ : Integrable (fun x => R x^2) ν) :
    let T (z : A × Ω) := (brownianBallExit B (R z.1) z.2).toReal
    Integrable T (ν.prod P) ∧ (∫ z, T z ∂ν.prod P) = (∫ x, R x^2 ∂ν) ∧
      ∀ p : ℝ, 2 ≤ p → eLpNorm T (.ofReal p) (ν.prod P) ≤
        .ofReal (128*p) * eLpNorm R (.ofReal (2*p)) ν ^ 2 := by
  let : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  intro T
  obtain ⟨C,hC,hc,he⟩ := standardBrownian_continuous_version hB
  let S (z : A × Ω) := (brownianBallExit C (R z.1) z.2).toReal
  have hS : Measurable S := ENNReal.measurable_toReal.comp (measurable_random_exit hC.measurable hc hR)
  have heq : S =ᵐ[ν.prod P] T := by
    filter_upwards [((measurePreserving_snd (μ := ν) (ν := P)).quasiMeasurePreserving.ae he)] with z hz
    exact congrArg ENNReal.toReal (brownianBallExit_congr (R z.1) z.2 hz)
  have hmean (a : A) := brownian_ball_exit_clock hC hd (hr a)
  have hnorm (a : A) : (∫ w, ‖S (a,w)‖ ∂P) = R a^2 := by
    simp only [S,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (hmean a).2.2.1
  have hInt : Integrable S (ν.prod P) := (integrable_prod_iff hS.aestronglyMeasurable).mpr
    ⟨.of_forall fun a => (hmean a).2.1,by simpa only [hnorm] using h₂⟩
  refine ⟨hInt.congr heq,?_,?_⟩
  · rw [← integral_congr_ae heq,integral_prod S hInt]
    exact integral_congr_ae (.of_forall fun a => (hmean a).2.2.1)
  intro p hp
  have hp₀ : 0 < p := by linarith
  let q := ENNReal.ofReal p
  let L (a : A) := (128*p)*‖R a‖^(2 : ℝ)
  have hf (a : A) : eLpNorm (fun w => S (a,w)) q P ≤ ‖L a‖ₑ := by
    have h := (brownian_ball_exit_tail_Lp hC hd (hr a)).2 p hp
    have hL : L a = 128*(R a)^2*p := by simp [L,Real.norm_eq_abs];ring
    rw [hL,Real.enorm_eq_ofReal (by positivity)]
    exact h
  rw [← eLpNorm_congr_ae heq]
  calc
    eLpNorm S q (ν.prod P) ≤ eLpNorm L q ν := by
      change eLpNorm S (.ofReal p) _ ≤ eLpNorm L (.ofReal p) _
      rw [exit_moment_formula _ S hp₀,exit_moment_formula _ L hp₀,lintegral_prod _ (hS.enorm.pow_const p).aemeasurable]
      apply ENNReal.rpow_le_rpow _ (by positivity)
      apply lintegral_mono
      intro a
      have h := ENNReal.rpow_le_rpow (hf a) hp₀.le
      change eLpNorm (fun w => S (a,w)) (.ofReal p) P ^ p ≤ _ at h
      rw [exit_moment_formula _ _ hp₀,← ENNReal.rpow_mul,one_div_mul_cancel hp₀.ne',ENNReal.rpow_one] at h
      exact h
    _ = _ := by
      change eLpNorm ((128*p) • (fun a => ‖R a‖^(2 : ℝ))) q ν = _
      rw [eLpNorm_const_smul,eLpNorm_norm_rpow R (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_mul hp₀.le,mul_comm p 2,ENNReal.rpow_two]
      rw [Real.enorm_eq_ofReal (by positivity)]

end Capacity.Paper62
