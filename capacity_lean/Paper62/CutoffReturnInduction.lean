import Paper62.CutoffSmallBall
import Paper62.ReturnScales

/-! Closing the shorter-time return induction for the cutoff process. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- The cutoff return estimate on page 5 holds through the whole base
horizon without a shorter-time premise. The bound applies to closed balls
at every center and implies the $n^{-10}$ input used earlier in Section 2. -/
theorem cutoff_return_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ n : ℕ, d^100 ≤ n → n ≤ baseHorizon α d → ∀ x : Space d,
      let a := unitVolumeRadius d
      let P := cutoffInnovationLaw hd μ
      P {w | (sampledCutoffRun a config (0,∅) w n).1 ∈ closedBall x (a*(n : ℝ)^(1/4 : ℝ))} ≤
        ENNReal.ofReal (2*(n : ℝ)^(-(d : ℝ)/5)) := by
  obtain ⟨h₀,hpos,hball⟩ := cutoff_smallBall.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ hp₁ hsmall α hα hαh
  filter_upwards [hball h₁ hp₁ hsmall α hα hαh, eventually_ge_atTop 4000000] with d hball hdim
  intro hd Ω _ μ _ config hp hc n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hnN x a P
    have hn₁ : 1 ≤ n := (one_le_pow₀ hd).trans hn
    have hret (j : ℕ) (hj : d^100 ≤ j) (hjn : j < n) :
        P {w | ‖(sampledCutoffRun a config (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹) := by
      have h := ih j hjn hj (hjn.le.trans hnN) 0
      exact (by simpa [mem_closedBall, dist_zero_right] using h :
        P {w | ‖(sampledCutoffRun a config (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
          ENNReal.ofReal (2*(j : ℝ)^(-(d : ℝ)/5)) ).trans
        (ENNReal.ofReal_le_ofReal (cutoff_return_scales hdim hj).2.2)
    obtain ⟨hkn,hscale,_⟩ := cutoff_return_scales hdim hn
    have hR : 0 < (n : ℝ)^(1/4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₁) _
    have ha : 0 < a := unitVolumeRadius_pos d
    have h := hball hd hp hc n hn₁ hnN hret hkn (2*(n : ℝ)^(1/4 : ℝ)) (by positivity) x
    apply (le_trans (measure_mono ?_) h).trans (ENNReal.ofReal_le_ofReal hscale)
    intro w hw
    exact closedBall_subset_ball (by nlinarith only [mul_pos ha hR]) hw

/-- Lemma 2.3 at the prescribed base horizon after closing its induction
input. The exception controls all centers and all normalized radii at once. -/
theorem cutoff_sparse_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      let N := baseHorizon α d
      let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      (cutoffInnovationLaw hd μ) {w | ¬ sparsePositions a (Real.exp (h₁*d))
        (fun i => (Y (0,∅) w i).1) N} ≤
        ENNReal.ofReal (Real.exp (-2*(Real.log (4*N))^8)) := by
  obtain ⟨hr,hpr,hret⟩ := cutoff_return_through_base.{u}
  obtain ⟨hs,hps,hocc⟩ := sparse_cutoff_occupation.{u}
  refine ⟨min hr hs,lt_min hpr hps,?_⟩
  intro h₁ hp₁ hsmall α hα hαh
  filter_upwards [hret h₁ hp₁ (hsmall.trans (min_le_left ..)) α hα hαh,
    hocc h₁ hp₁ (hsmall.trans (min_le_right ..)) α hα hαh, eventually_ge_atTop 4000000]
    with d hret hocc hdim
  intro hd Ω _ μ _ config hp hc N a Y
  have hN := baseHorizon_spec α d
  have hN₁ : 1 ≤ N := by
    obtain ⟨j,hj⟩ := hN.1.1.1
    change 1 ≤ baseHorizon α d
    rw [hj]; exact one_le_pow₀ (by decide)
  apply hocc hd hp hc N hN₁ hN.2 N le_rfl
  intro j hj hjN
  have h := (hret hd hp hc j hj hjN.le 0).trans
    (ENNReal.ofReal_le_ofReal (cutoff_return_scales hdim hj).2.2)
  simpa [mem_closedBall, dist_zero_right] using h

end Capacity.Paper62
