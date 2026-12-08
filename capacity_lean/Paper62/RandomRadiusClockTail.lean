import Paper62.RandomRadiusClock

/-! A clock tail for one Brownian exit at an independently sampled physical radius. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Capacity.Paper62

/-- Average the unit-ball exit tail at a deterministic radius cutoff. Only
the radius draw is independent of the Brownian trajectory. -/
theorem random_radius_clock_tail {d : ℕ} {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure A} [IsProbabilityMeasure ν] {B : ℝ≥0 → Ω → Space d}
    (hB : StandardBrownianMotion B P) (hd : 0 < d) (R : A → ℝ) (hm : Measurable R)
    (nonneg : ∀ a, 0 ≤ R a) (r : ℝ) (k : ℕ) :
    (ν.prod P) {z | 8*r^2*k < (brownianBallExit B (R z.1) z.2).toReal} ≤
      ν {a | r < R a} + (1/2:ℝ≥0∞)^k := by
  let := hB.gaussian.isProbabilityMeasure
  obtain ⟨C,hC,continuous,eq⟩ := standardBrownian_continuous_version hB
  let bad := {a | r < R a}
  let good := {z : A × Ω | R z.1 ≤ r ∧ 8*r^2*k < (brownianBallExit C (R z.1) z.2).toReal}
  have mBad : MeasurableSet bad := measurableSet_lt measurable_const hm
  have mGood : MeasurableSet good := (measurableSet_le (hm.comp measurable_fst) measurable_const).inter
    (measurableSet_lt measurable_const (ENNReal.measurable_toReal.comp (measurable_random_exit hC.measurable continuous hm)))
  have tail : (ν.prod P) good ≤ (1/2:ℝ≥0∞)^k := by
    rw [Measure.prod_apply mGood]
    apply (lintegral_mono (g:=fun _ => (1/2:ℝ≥0∞)^k) ?_).trans_eq (by simp)
    intro a
    apply (measure_mono ?_).trans ((brownian_ball_exit_tail_Lp hC hd (nonneg a)).1 k)
    rintro w ⟨cut,large⟩
    have width := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (nonneg a) cut 2) (by norm_num : (0:ℝ)≤8)) (Nat.cast_nonneg (α:=ℝ) k)
    exact width.trans_lt large
  have sub : {z : A × Ω | 8*r^2*k < (brownianBallExit B (R z.1) z.2).toReal} ≤ᵐ[ν.prod P]
      (Prod.fst ⁻¹' bad ∪ good : Set (A × Ω)) := by
    filter_upwards [(measurePreserving_snd (μ:=ν) (ν:=P)).quasiMeasurePreserving.ae eq] with z agree
    intro far
    by_cases cut : R z.1 ≤ r
    · exact Or.inr ⟨cut,by rw [brownianBallExit_congr (R z.1) z.2 agree]; exact far⟩
    · exact Or.inl (lt_of_not_ge cut)
  apply (measure_mono_ae sub).trans ((measure_union_le ..).trans (add_le_add ?_ tail))
  exact (measurePreserving_fst (μ:=ν) (ν:=P)).measure_preimage mBad.nullMeasurableSet |>.le

end Capacity.Paper62
