import Paper62.FreeEscape
import Paper62.DiffusiveComparison

/-! Transfer the positive-radius estimate to the cutoff walk, as in (2.3). -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- Equation (2.3) with explicit absolute lower bounds. The conclusion holds
at every positive lag through the induction time, on any deterministic block. -/
theorem cutoff_diffusive_escape.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ 2*Real.exp (Real.exp (α*d)) → ∀ n ≤ N,
      let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ start j : ℕ, 1 ≤ j → j ≤ n →
        1/536 ≤ π.real {w | a*Real.sqrt j/6 ≤ ‖(cutoffBlockState a config start w (start+j)).1‖} := by
  obtain ⟨c,h₀,hc₀,hpos,hcmp⟩ := cutoff_diffusive_comparison.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ hpos₁ hh α hα hαh
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc₀))
  filter_upwards [hcmp h₁ hpos₁ hh α hα hαh,hq.eventually_lt_const (by norm_num : (0 : ℝ) < 1/200)] with d hcmp hsmall
  intro hd Ω _ μ _ config hp hc N hN hmax n hn a Y π hret b j hj hjn
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : ℕ => μ.prod (uniformDirection d))))
  let R := a*Real.sqrt j
  let X := fun w => (cutoffBlockState a config b w (b+j)).1
  let Z := freeBlockEndpoint a config b j
  let D := cutoffDifference a config b j
  let A := {w | R/6 ≤ ‖X w‖}
  let E := {w | (R/6)^2 ≤ ‖D w‖^2}
  have ha : 0 < a := unitVolumeRadius_pos d
  have hR : 0 < R := mul_pos ha (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj))
  have hDL : MemLp D 2 π := MemLp.of_bound (cutoffDifference_measurable a hc b j).aestronglyMeasurable _
    (ae_of_all _ (cutoffDifference_le_length ha.le config b j))
  have hD₂ : Integrable (fun w => ‖D w‖^2) π := by
    simpa using hDL.integrable_norm_rpow (by norm_num) (by norm_num)
  have hD : (eLpNorm D 2 π).toReal ≤ R/200 := by
    have hh := hcmp hd hp hc N hN hmax n hn hret b j hj hjn
    apply ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal (by positivity))).trans
    rw [mul_comm (-c),Real.exp_nat_mul]
    change Real.exp (-c)^d < 1/200 at hsmall
    have := mul_le_mul_of_nonneg_left hsmall.le hR.le
    dsimp only [R] at *
    linarith only [this]
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all π (fun w => sq_nonneg ‖D w‖)) hD₂ ((R/6)^2)
  change (R/6)^2*π.real E ≤ _ at hm
  rw [← eLpNorm_two_toReal_sq hDL] at hm
  have hprob : π.real E ≤ 1/536 := by
    apply le_of_mul_le_mul_left (a := R^2) _ (sq_pos_of_pos hR)
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hD 2
    linarith only [hm,hsq,sq_nonneg R]
  have hsub : {w | R/3 ≤ ‖Z w‖} ⊆ A ∪ E := by
    intro w hw
    by_cases h : R/6 ≤ ‖X w‖
    · exact Or.inl h
    · apply Or.inr
      change (R/6)^2 ≤ ‖D w‖^2
      have hn := norm_sub_le (X w) (D w)
      have hid : X w - D w = Z w := by change X w - (X w - Z w) = Z w; abel
      rw [hid] at hn
      have hsmall : ‖X w‖ < R/6 := lt_of_not_ge h
      change R/3 ≤ ‖Z w‖ at hw
      exact pow_le_pow_left₀ (by positivity : 0 ≤ R/6) (show R/6 ≤ ‖D w‖ by linarith only [hw,hsmall,hn]) 2
  have h := (freeBlockEndpoint_escape hd hp hc b j hj).trans
    ((measureReal_mono (μ := π) hsub).trans (measureReal_union_le A E))
  change 1/536 ≤ π.real A
  linarith

end Capacity.Paper62
