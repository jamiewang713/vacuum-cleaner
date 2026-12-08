import Paper62.RandomRadiusClock
import Paper62.DyadicJoinMoment

/-! The Brownian clock for one independently sampled fresh block from the
original greedy walk, in the spatial units used in Section 2.3. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Capacity.Paper62

/-- Sample the normalized radius of an actual b-step endpoint independently
of Brownian motion. Its exit clock has the prescribed mean and the moment
bound of order b p⁴ on page 7. -/
theorem fresh_block_exit_moment_through_base.{u,v} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config →
      ∀ {Ξ : Type v} [MeasurableSpace Ξ] {P : Measure Ξ} {B : ℝ≥0 → Ξ → Space d},
      StandardBrownianMotion B P →
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      let ν := poissonGreedyLaw μ config 0
      ∀ b : ℕ, b ≤ N → ∀ p : ℝ, 2 ≤ p → 2*p ≤ 100*Real.log (4*N)^2 →
      let T (z : Path d × Ξ) := (brownianBallExit B (‖z.1 b‖/a) z.2).toReal
      (∫ z, T z ∂ν.prod P) = (∫ w, ‖w b‖^2 ∂ν)/a^2 ∧
      eLpNorm T (.ofReal p) (ν.prod P) ≤ .ofReal (132710400*b*p^4) := by
  obtain ⟨h₀,hpos,H⟩ := ordinary_diffusive_Lp_through_base.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ h₁p hh α hα hα₁
  filter_upwards [H h₁ h₁p hh α hα hα₁,eventually_ge_atTop 1] with d hx hd
  intro Ω _ μ config hP Ξ _ P B hB a N ν b hb p hp hup T
  let : IsProbabilityMeasure ν := hP.greedyLaw_isProbabilityMeasure _
  let R (w : Path d) := ‖w b‖/a
  have ha : 0 < a := unitVolumeRadius_pos d
  have hpp : 0 < p := by linarith
  have hm : Measurable R := (measurable_pi_apply b).norm.div_const a
  have hRp : ∀ w, 0 ≤ R w := fun w => div_nonneg (norm_nonneg _) ha.le
  have hq : (2 : ℝ≥0∞) ≤ .ofReal (2*p) := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hX := hx hP b hb (2*p) (by linarith) hup
  let K := 720*p*Real.sqrt (2*p)*Real.sqrt b
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hR : eLpNorm R (.ofReal (2*p)) ν ≤ .ofReal K := by
    have he : R = a⁻¹ • fun w : Path d => ‖w b‖ := by funext w; dsimp [R]; ring
    rw [he,eLpNorm_const_smul,eLpNorm_norm,Real.enorm_eq_ofReal (inv_nonneg.mpr ha.le)]
    apply (mul_le_mul_of_nonneg_left hX bot_le).trans_eq
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
    apply congrArg ENNReal.ofReal
    change a⁻¹*(360*a*(2*p)*Real.sqrt (2*p)*Real.sqrt b) = _
    dsimp only [K]
    field_simp
    ring
  have hmem : MemLp R (.ofReal (2*p)) ν := ⟨hm.aestronglyMeasurable,hR.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨_,hmean,hmom⟩ := independent_radius_exit_clock hB hd R hm hRp (hmem.mono_exponent hq).integrable_sq
  refine ⟨hmean.trans ?_, (hmom p hp).trans ?_⟩
  · simp only [R,div_pow,integral_div]
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le hR 2) bot_le).trans_eq
    rw [← ENNReal.ofReal_pow hK,← ENNReal.ofReal_mul (by positivity)]
    apply congrArg ENNReal.ofReal
    dsimp only [K]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (Nat.cast_nonneg b)]
    ring

end Capacity.Paper62
