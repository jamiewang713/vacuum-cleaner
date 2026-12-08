import Paper62.CutoffComparison

/-! Exponentially small L² error on the leaves of the dyadic comparison in (2.2). -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

theorem cutoffDifference_nonzero_probability {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (hc : Measurable config) (b m : ℕ) :
    let a := unitVolumeRadius d
    (cutoffInnovationLaw hd μ) {w | cutoffDifference a config b m w ≠ 0} ≤
      ENNReal.ofReal ((m : ℝ)*(1+m)*2.1^4*(1.05*Real.sqrt 3/2)^d) := by
  intro a
  let π := cutoffInnovationLaw hd μ
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  obtain ⟨z,_⟩ := nonempty_of_measure_ne_zero (μ := ν) (s := univ) (by simp [ν])
  have hs : SparseCutoffState (d := d) a 1 (0,∅) := by
    refine ⟨0,fun _ => config z.1,fun _ => z.2,0,rfl,?_⟩
    intro x u hu
    apply (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans
    simp only [Finset.card_range,Nat.zero_add,Nat.cast_one,one_mul]
    exact one_le_pow₀ hu
  let T := {w | cutoffDifference a config 0 m w ≠ 0}
  have he : {w | cutoffDifference a config b m w ≠ 0} = noiseTail b ⁻¹' T := by
    ext w
    exact not_congr (congrArg (· = 0) (cutoffDifference_shift a config b m w) |>.to_iff)
  have hT : MeasurableSet T := (measurableSet_eq_fun (cutoffDifference_measurable a hc 0 m) measurable_const).compl
  change π _ ≤ _
  rw [he,← Measure.map_apply (measurable_noiseTail b) hT,show π.map (noiseTail b) = π from noiseTail_law ν b]
  apply ((measure_mono _).trans (cutoffRun_disagreement_through hd hp hc hs m)).trans
  · rw [← ENNReal.ofReal_natCast m,← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  · intro w hw
    by_contra! hn
    let Y := sampledCutoffRun a config (0,∅) w
    let Z := freeCutoffPath a 0 (fun j => config (w j).1) (fun j => (w j).2)
    have h (j : ℕ) (hj : j ≤ m) : (Y j).1 = Z j := by
      induction j with
      | zero => simp [Z,freeCutoffPath,Y,sampledCutoffRun,cutoffRun]
      | succ j ih =>
        have hstep : (Y (j+1)).1 = (Y j).1 + freeCutoffIncrement a (config (w j).1) (w j).2 := by
          by_contra hmis; exact hn ⟨j,by omega,hmis⟩
        rw [hstep,ih (by omega)]
        exact (freeCutoffPath_succ ..).symm
    apply hw
    have h₀ : noiseTail 0 w = w := by funext i; simp [noiseTail]
    simp only [cutoffDifference,freeBlockEndpoint_eq,cutoffBlockState,Nat.zero_add,Nat.sub_zero,h₀]
    exact sub_eq_zero.mpr (h m le_rfl)

/-- For all lengths through an exponential scale, starting at any deterministic
index, the unnormalized L² comparison error is exponentially small in dimension,
in units of the unit-volume radius. No shorter-time return input is needed. -/
theorem short_cutoff_comparison_L2.{u} :
    ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d, ∀ {Ω : Type u} [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config → Measurable config → ∀ b m : ℕ, (m : ℝ) ≤ 1.01^d →
      eLpNorm (cutoffDifference (unitVolumeRadius d) config b m) 2 (cutoffInnovationLaw hd μ) ≤
        ENNReal.ofReal (unitVolumeRadius d * (0.995 : ℝ)^d) := by
  filter_upwards [(isLittleO_pow_pow_of_lt_left (by norm_num : (0 : ℝ) ≤ 0.95)
      (by norm_num : (0.95 : ℝ) < 0.98^2)).bound (by norm_num : (0 : ℝ) < 1/40),
    (isLittleO_pow_pow_of_lt_left (by norm_num : (0 : ℝ) ≤ 1.01*0.98)
      (by norm_num : (1.01*0.98 : ℝ) < 0.995)).bound (by norm_num : (0 : ℝ) < 1/3)] with d h₁ h₂
  intro hd Ω _ μ _ config hp hc b m hm
  let a := unitVolumeRadius d
  let π := cutoffInnovationLaw hd μ
  let f := cutoffDifference a config b m
  let T := {w | f w ≠ 0}
  have hT : MeasurableSet T := (measurableSet_eq_fun (cutoffDifference_measurable a hc b m) measurable_const).compl
  have ha : 0 < a := unitVolumeRadius_pos d
  have h₁' : 40*(0.95 : ℝ)^d ≤ ((0.98 : ℝ)^2)^d := by
    simp only [Real.norm_of_nonneg (by positivity : 0 ≤ (0.95 : ℝ)^d),
      Real.norm_of_nonneg (by positivity : 0 ≤ ((0.98 : ℝ)^2)^d)] at h₁
    linarith only [h₁]
  have h₂' : 2.1*(1.01*0.98 : ℝ)^d ≤ (0.995 : ℝ)^d := by
    simp only [Real.norm_of_nonneg (by positivity : 0 ≤ (1.01*0.98 : ℝ)^d),
      Real.norm_of_nonneg (by positivity : 0 ≤ (0.995 : ℝ)^d)] at h₂
    linarith only [h₂,show 0 ≤ (1.01*0.98 : ℝ)^d by positivity]
  have hB : π T ≤ (ENNReal.ofReal ((0.98 : ℝ)^d))^2 := by
    apply (cutoffDifference_nonzero_probability hd hp hc b m).trans
    rw [← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hroot : Real.sqrt 3 ≤ 1.74 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),sq_nonneg (Real.sqrt 3-1.74)]
    calc
      _ ≤ (1.01 : ℝ)^d*(2*1.01^d)*2.1^4*(0.92 : ℝ)^d := by
        gcongr
        · linarith only [hm,one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.01) (n := d)]
        · linarith
      _ = (2*2.1^4)*(1.01*1.01*0.92 : ℝ)^d := by rw [mul_pow,mul_pow]; ring
      _ ≤ 40*(0.95 : ℝ)^d := by gcongr <;> norm_num
      _ ≤ _ := by simpa only [← pow_mul,Nat.mul_comm] using h₁'
  let R := (2*(1.05*a))*m
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have he (w) : ‖f w‖ ≤ ‖T.indicator (fun _ => R) w‖ := by
    by_cases h : w ∈ T
    · rw [indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg hR]
      exact cutoffDifference_le_length ha.le config b m w
    · have hz : f w = 0 := not_not.mp h
      rw [indicator_of_notMem h,hz,norm_zero,norm_zero]
  apply (eLpNorm_mono he (p := 2) (μ := π)).trans
  rw [eLpNorm_indicator_const hT (by norm_num) (by norm_num),Real.enorm_of_nonneg hR,ENNReal.toReal_ofNat,one_div]
  have hr := ENNReal.rpow_le_rpow hB (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  rw [show (2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num,ENNReal.pow_rpow_inv_natCast (by decide)] at hr
  apply (mul_le_mul_right hr (ENNReal.ofReal R)).trans
  rw [← ENNReal.ofReal_mul hR]
  apply ENNReal.ofReal_le_ofReal
  calc
    R*(0.98 : ℝ)^d ≤ ((2*(1.05*a))*1.01^d)*0.98^d := by dsimp [R]; gcongr
    _ = a*(2.1*(1.01*0.98)^d) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂' ha.le

end Capacity.Paper62
