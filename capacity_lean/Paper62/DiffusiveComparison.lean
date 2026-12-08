import Paper62.ShortCutoffComparison
import Paper62.DyadicComparison

/-! The cutoff versus history-free L² estimate at the diffusive scale (2.2). -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- For each time in the induction range and every deterministic starting
index, the shared-stream L² discrepancy is at most an absolute exponential
in dimension times the diffusive length `a_d √j`. -/
theorem cutoff_diffusive_comparison.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ 2*Real.exp (Real.exp (α*d)) → ∀ n ≤ N,
      let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ start j : ℕ, 1 ≤ j → j ≤ n → eLpNorm (cutoffDifference a config start j) 2 π ≤
        ENNReal.ofReal (a*Real.exp (-c*d)*Real.sqrt j) := by
  obtain ⟨h₀,hpos,hjoin⟩ := cutoff_join_estimate.{u}
  refine ⟨-Real.log 0.999,h₀,neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)),hpos,?_⟩
  intro h₁ hpos₁ hh α hα hαh
  filter_upwards [hjoin h₁ hpos₁ hh α hα hαh,short_cutoff_comparison_L2.{u},
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 1.01)).eventually_ge_atTop 2,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 1.01*0.999^2)).eventually_ge_atTop 1936]
    with d hjoin hshort hscale hampl
  intro hd Ω _ μ _ config hp hc N hN hmax n hn a Y π hret start j hj hjn
  let F (s m : ℕ) := (eLpNorm (cutoffDifference a config s m) 2 π).toReal
  let B := ⌊(1.01 : ℝ)^d⌋₊
  have ha : 0 < a := unitVolumeRadius_pos d
  have hB : 0 < B := Nat.floor_pos.mpr (by linarith only [hscale])
  have hb' : (B : ℝ) ≤ 1.01^d := Nat.floor_le (by positivity)
  have hhalf : (1.01 : ℝ)^d ≤ 2*B := by
    have h := Nat.lt_floor_add_one ((1.01 : ℝ)^d)
    change (1.01 : ℝ)^d < B+1 at h
    linarith only [h,hscale]
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : ℕ => μ.prod (uniformDirection d))))
  have hfinite (s m : ℕ) : eLpNorm (cutoffDifference a config s m) 2 π ≠ ∞ :=
    (MemLp.of_bound (cutoffDifference_measurable a hc s m).aestronglyMeasurable _
      (ae_of_all _ (cutoffDifference_le_length ha.le config s m))).2.ne
  have hleaf (s m : ℕ) (hm : m ≤ B) : F s m ≤ a*0.995^d := by
    have h := hshort hd hp hc s m ((Nat.cast_le.mpr hm).trans hb')
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hl (s m : ℕ) (hm : m ≤ B) (_ : m ≤ n) : F s m ≤ a := by
    apply (hleaf s m hm).trans
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 0.995) (by norm_num) (n := d)) ha.le)
  have hsplit (s b l : ℕ) (hbl : b+l ≤ n) : F s (b+l) ≤ 7*a + Real.sqrt ((F s b)^2+(F (s+b) l)^2) := by
    have hJ := (hjoin hd hp hc N hN hmax n hn hret s b l hbl).2
    apply (cutoffDifference_bisection hd hp hc ha.le s b l).trans
    apply add_le_add_left
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ).trans_eq (ENNReal.toReal_ofReal (by positivity))
  rw [neg_neg,mul_comm (Real.log _),Real.exp_nat_mul,Real.exp_log (by norm_num)]
  apply (ENNReal.ofReal_toReal (hfinite start j)).symm.le.trans
  apply ENNReal.ofReal_le_ofReal
  change F start j ≤ _
  by_cases hjB : j ≤ B
  · have hroot : 1 ≤ Real.sqrt (j : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hj)
    calc
      F start j ≤ a*0.995^d := hleaf start j hjB
      _ ≤ a*(0.999 : ℝ)^d := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hroot
  have hbound := balanced_bisection_bound F hB (show 0 ≤ 7*a by positivity)
    (fun _ _ => ENNReal.toReal_nonneg) hl hsplit start j hjn (Nat.lt_of_not_ge hjB)
  have hcoef : (968 : ℝ) ≤ B*((0.999 : ℝ)^d)^2 := by
    change 1936 ≤ (1.01*0.999^2 : ℝ)^d at hampl
    rw [mul_pow,← pow_mul,Nat.mul_comm 2 d,pow_mul] at hampl
    linarith only [hampl,mul_le_mul_of_nonneg_right hhalf (sq_nonneg ((0.999 : ℝ)^d))]
  have hsq : (F start j)^2 ≤ (a*0.999^d*Real.sqrt (j : ℝ))^2 := by
    apply le_of_mul_le_mul_left (a := (B : ℝ)) _ (Nat.cast_pos.mpr hB)
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hbound,mul_le_mul_of_nonneg_right hcoef (show 0 ≤ a^2*(j : ℝ) by positivity)]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq

end Capacity.Paper62
