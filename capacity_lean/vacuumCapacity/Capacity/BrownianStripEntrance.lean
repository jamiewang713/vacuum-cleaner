import Capacity.BrownianHeldStrip
import Capacity.BrownianStripContinuation
import Capacity.BrownianExitInformation

/-! The one-dimensional Brownian strip entrance probability is linear in
the distance from the boundary. The upper-exit probability, the simultaneous
continuation event, its measurability, and restart are all derived results. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace Capacity

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

private theorem exit_then_held_strip
    {lo hi T : ℝ≥0} (hloT : lo ≤ T) (hThi : T ≤ hi)
    {x b : ℝ} (hb4 : b < 4) {ω : Ω}
    (hupper : x + B (brownianIntervalExit B x b (lo / 2) ω) ω = b)
    (hheld : ω ∈ brownianHeldStripEvent
      (fun s ω ↦ B (brownianIntervalExit B x b (lo / 2) ω + s) ω -
        B (brownianIntervalExit B x b (lo / 2) ω) ω) b (lo / 2) hi) :
    ω ∈ brownianStripEvent B x T := by
  let τ := brownianIntervalExit B x b (lo / 2) ω
  have hτlo : τ ≤ lo / 2 := brownianIntervalExit_le x b (lo / 2) ω
  have hhalf : lo / 2 + lo / 2 = lo := by ring
  have hτT : τ ≤ T := hτlo.trans ((div_le_self zero_le (by norm_num)).trans hloT)
  have heq (s : ℝ≥0) (hs : τ ≤ s) :
      b + (B (τ + (s - τ)) ω - B τ ω) = x + B s ω := by
    rw [add_tsub_cancel_of_le hs]
    change x + B τ ω = b at hupper
    linarith
  constructor
  · intro s hs
    by_cases h : s < τ
    · have hin : x + B s ω ∈ Ioo 0 b := not_not.mp
        (notMem_of_lt_hittingBtwn (n := (0 : ℝ≥0)) (m := lo / 2) (ω := ω)
          (u := fun t ω ↦ x + B t ω) (s := (Ioo 0 b)ᶜ) h zero_le)
      exact ⟨hin.1, hin.2.trans hb4⟩
    · have hss : τ ≤ s := le_of_not_gt h
      have hh := hheld.1 (s - τ) ⟨zero_le, (tsub_le_self.trans hs.2).trans hThi⟩
      change b + (B (τ + (s - τ)) ω - B τ ω) ∈ Ioo 0 4 at hh
      rwa [heq s hss] at hh
  · have hlow : lo / 2 ≤ T - τ := by
      apply (le_tsub_iff_right hτT).mpr
      calc
        lo / 2 + τ ≤ lo / 2 + lo / 2 := add_le_add le_rfl hτlo
        _ = lo := hhalf
        _ ≤ T := hloT
    have hh := hheld.2 (T - τ) ⟨hlow, tsub_le_self.trans hThi⟩
    change b + (B (τ + (T - τ)) ω - B τ ω) ∈ Ioo 2 3 at hh
    rw [heq T hτT] at hh
    exact ⟨hh.1.le, hh.2.le⟩

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Direct composition at the actual upper-exit time. The right-hand
factor is the probability of the concrete fresh-future holding event. -/
theorem brownian_exit_held_strip_lower
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun s ↦ B s ω))
    {lo hi T : ℝ≥0} (hloT : lo ≤ T) (hThi : T ≤ hi)
    {x b : ℝ} (hx : 0 < x) (hxb : x < b) (hb4 : b < 4)
    (hscale : 8 * b ^ 2 ≤ ((lo / 2 : ℝ≥0) : ℝ)) :
    (7 * x / (8 * b)) * P.real (brownianHeldStripEvent
      (fun s ω ↦ B (brownianIntervalExit B x b (lo / 2) ω + s) ω -
        B (brownianIntervalExit B x b (lo / 2) ω) ω) b (lo / 2) hi) ≤
      P.real (brownianStripEvent B x T) := by
  classical
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let τ := brownianIntervalExit B x b (lo / 2)
  let R : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (τ ω + s) ω - B (τ ω) ω
  let A : Set Ω := {ω | x + B (τ ω) ω = b}
  let H := brownianHeldStripEvent R b (lo / 2) hi
  have hhalf : lo / 2 ≤ hi := (div_le_self zero_le (by norm_num)).trans (hloT.trans hThi)
  have hjoint := measurable_uncurry_of_continuous_of_measurable hcont hBm
  have hτ s := brownianIntervalExit_stopping hcont x b (lo / 2) s
  have hA s := brownian_exit_upper_event_known hB hBm hcont x b (lo / 2) s
  have hind := brownian_restart_indep_stopping_event hB hjoint τ hτ hA
  have hAi : MeasurableSet[MeasurableSpace.comap (A.indicator (1 : Ω → ℝ)) inferInstance] A := by
    have heq : A = (A.indicator (1 : Ω → ℝ)) ⁻¹' {1} := by
      ext ω
      simp [Set.indicator]
    have hm := (comap_measurable (A.indicator (1 : Ω → ℝ))) (measurableSet_singleton 1)
    convert hm using 1
  let mf := MeasurableSpace.comap (fun ω s ↦ R s ω) inferInstance
  have hRc ω : Continuous (fun s ↦ R s ω) :=
    ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hRmf s : @Measurable Ω ℝ mf _ (R s) :=
    (measurable_pi_apply s).comp (comap_measurable (fun ω s ↦ R s ω))
  have hH : MeasurableSet[mf] H := brownianHeldStripEvent_measurable hRc hRmf b hhalf
  have hind' := hind.meas_inter hAi hH
  have hprod : P.real (A ∩ H) = P.real A * P.real H := by
    change (P (A ∩ H)).toReal = _
    rw [hind', ENNReal.toReal_mul]
    rfl
  have ha : 7 * x / (8 * b) ≤ P.real A :=
    brownian_interval_upper_exit_seven_eighths (mΩ := mΩ) hB hBm hx hxb hscale
  have hsub : A ∩ H ⊆ brownianStripEvent B x T := by
    intro ω hω
    exact exit_then_held_strip hloT hThi hb4 hω.1 hω.2
  change (7 * x / (8 * b)) * P.real H ≤ _
  calc
    _ ≤ P.real A * P.real H := mul_le_mul_of_nonneg_right ha measureReal_nonneg
    _ = P.real (A ∩ H) := hprod.symm
    _ ≤ _ := measureReal_mono hsub

universe u

/-- The complete one-dimensional near-boundary strip estimate, uniform
over the probability space, Brownian process, starting distance, and time.
No exit, continuation, or strong Markov statement is a hypothesis. -/
theorem brownian_strip_entrance_uniform
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type u} [MeasurableSpace Ω]
      {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ},
      IsBrownianReal B P → (∀ t, Measurable (B t)) →
      ∀ {x : ℝ}, 0 < x → x ≤ 3 / 4 →
      ∀ {T : ℝ≥0}, lo ≤ T → T ≤ hi → c * x ≤ P.real (brownianStripEvent B x T) := by
  let b : ℝ := min (1 / 2) (Real.sqrt lo / 4)
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hbhalf : b ≤ 1 / 2 := min_le_left _ _
  have hbsqrt : b ≤ Real.sqrt lo / 4 := min_le_right _ _
  have hscale : 8 * b ^ 2 ≤ ((lo / 2 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_ofNat]
    nlinarith [Real.sq_sqrt lo.coe_nonneg]
  have hhalf : (0 : ℝ≥0) < lo / 2 := by positivity
  have hhalfhi : lo / 2 ≤ hi := (div_le_self zero_le (by norm_num)).trans hlohi
  obtain ⟨c₁, hc₁, hcompact⟩ := brownian_strip_continuation_uniform hlo hlohi hb
  obtain ⟨c₂, hc₂, hheld⟩ := brownian_held_strip_uniform hhalf hhalfhi hb
  let c := min c₁ (7 * c₂ / (8 * b))
  have hc : 0 < c := lt_min hc₁ (by positivity)
  refine ⟨c, hc, ?_⟩
  intro Ω mΩ P B hB hBm x hx hx34 T hloT hThi
  by_cases hbx : b ≤ x
  · calc
      c * x ≤ c := by nlinarith [hc.le]
      _ ≤ c₁ := min_le_left _ _
      _ ≤ _ := hcompact hB hBm hbx hx34 hloT hThi
  · have hxb : x < b := lt_of_not_ge hbx
    have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
    obtain ⟨C, hC, hCm, hCc, heq⟩ := brownian_continuous_version hB hBm
    let τ := brownianIntervalExit C x b (lo / 2)
    let R : ℝ≥0 → Ω → ℝ := fun s ω ↦ C (τ ω + s) ω - C (τ ω) ω
    have hR : IsBrownianReal R P := brownian_restart_at_intervalExit hC hCm hCc x b (lo / 2)
    have hτm := brownianIntervalExit_measurable hCm hCc x b (lo / 2)
    have hjoint := measurable_uncurry_of_continuous_of_measurable hCc hCm
    have hRm s : Measurable (R s) :=
      (hjoint.comp ((hτm.add_const s).prodMk measurable_id)).sub
        (hjoint.comp (hτm.prodMk measurable_id))
    have hH : c₂ ≤ P.real (brownianHeldStripEvent R b (lo / 2) hi) :=
      hheld hR hRm le_rfl (by linarith)
    have hcompose := brownian_exit_held_strip_lower hC hCm hCc hloT hThi hx hxb
      (by linarith : b < 4) hscale
    have hCbound : c * x ≤ P.real (brownianStripEvent C x T) := by
      calc
        c * x ≤ (7 * c₂ / (8 * b)) * x :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le
        _ = (7 * x / (8 * b)) * c₂ := by ring
        _ ≤ (7 * x / (8 * b)) * P.real (brownianHeldStripEvent R b (lo / 2) hi) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
        _ ≤ _ := hcompose
    have hev : brownianStripEvent C x T =ᵐ[P] brownianStripEvent B x T := by
      filter_upwards [heq] with ω hω
      change ((∀ s ∈ Icc 0 T, x + C s ω ∈ Ioo 0 4) ∧ x + C T ω ∈ Icc 2 3) =
        ((∀ s ∈ Icc 0 T, x + B s ω ∈ Ioo 0 4) ∧ x + B T ω ∈ Icc 2 3)
      simp only [hω]
    exact hCbound.trans_eq (measureReal_congr hev)

end Capacity
