import Capacity.BrownianTubeGeometry

/-! Quantitative confinement by recentering at deterministic block times.
The sign of the current endpoint selects one of two fixed fresh events.
Their probabilities follow from Gaussian densities and the maximal bound;
no conditional probability estimate is assumed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

theorem gaussianUnitDensityFloor_ge_eighth : (1 / 8 : ℝ) ≤ gaussianUnitDensityFloor := by
  have hs : Real.sqrt (2 * Real.pi) ≤ 4 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith [Real.pi_le_four]
  have hs0 : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hi : (1 / 4 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hs0 hs
  have he : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  exact (by norm_num : (1 / 8 : ℝ) = 1 / 4 * (1 / 2)) ▸
    mul_le_mul hi he (by norm_num) (inv_nonneg.mpr hs0.le)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem brownian_recenter_step_lower
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {Δ : ℝ≥0} (hΔ : 0 < Δ) {a : ℝ}
    (ha : |a| ≤ Real.sqrt Δ / 2) :
    (1 / 16 : ℝ) ≤ P.real (brownianTubeStepEvent B Δ a
      (Real.sqrt Δ / 2) (4 * Real.sqrt Δ)) := by
  have hs : 0 < Real.sqrt (Δ : ℝ) := Real.sqrt_pos.mpr hΔ
  have h := brownian_tube_step_lower hB hBm hΔ
    (show 0 < Real.sqrt (Δ : ℝ) / 2 by positivity)
    (show 0 < 4 * Real.sqrt (Δ : ℝ) by positivity) (by linarith :
      |a| + Real.sqrt (Δ : ℝ) / 2 ≤ Real.sqrt (Δ : ℝ))
  have he : 2 * (Real.sqrt (Δ : ℝ) / 2) * gaussianUnitDensityFloor /
      Real.sqrt (Δ : ℝ) - (Δ : ℝ) / (4 * Real.sqrt (Δ : ℝ)) ^ 2 =
      gaussianUnitDensityFloor - 1 / 16 := by
    rw [mul_pow, Real.sq_sqrt Δ.coe_nonneg]
    field_simp
    ring
  rw [he] at h
  linarith [gaussianUnitDensityFloor_ge_eighth]

/-- In each block select the negative endpoint interval when the current
position is nonnegative, and the positive interval otherwise. -/
def brownianRecenteringBlocks (B : ℝ≥0 → Ω → ℝ) (Δ : ℝ≥0) (x : ℝ) : ℕ → Set Ω
  | 0 => univ
  | k + 1 =>
      ((brownianRecenteringBlocks B Δ x k ∩ {ω | 0 ≤ x + B ((k : ℝ≥0) * Δ) ω}) ∩
        brownianTubeStepEvent (fun s ω ↦ B ((k : ℝ≥0) * Δ + s) ω - B ((k : ℝ≥0) * Δ) ω)
          Δ (-Real.sqrt Δ / 2) (Real.sqrt Δ / 2) (4 * Real.sqrt Δ)) ∪
      ((brownianRecenteringBlocks B Δ x k \ {ω | 0 ≤ x + B ((k : ℝ≥0) * Δ) ω}) ∩
        brownianTubeStepEvent (fun s ω ↦ B ((k : ℝ≥0) * Δ + s) ω - B ((k : ℝ≥0) * Δ) ω)
          Δ (Real.sqrt Δ / 2) (Real.sqrt Δ / 2) (4 * Real.sqrt Δ))

omit mΩ in
private theorem recenter_eval_past {s t : ℝ≥0} (h : s ≤ t) :
    @Measurable Ω ℝ (brownianPast B t) _ (B s) :=
  (measurable_pi_apply (⟨s, h⟩ : Iic t)).comp
    (comap_measurable (fun ω (s : Iic t) ↦ B s ω))

omit mΩ in
theorem brownianRecenteringBlocks_measurable_past
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (Δ : ℝ≥0) (x : ℝ) (k : ℕ) :
    MeasurableSet[brownianPast B ((k : ℝ≥0) * Δ)] (brownianRecenteringBlocks B Δ x k) := by
  induction k with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    have ht : (k : ℝ≥0) * Δ ≤ ((k + 1 : ℕ) : ℝ≥0) * Δ := by
      push_cast
      nlinarith [show (0 : ℝ≥0) ≤ Δ from zero_le]
    have hA := (brownianPast_mono ht) _ ih
    have hD : MeasurableSet[brownianPast B (((k + 1 : ℕ) : ℝ≥0) * Δ)]
        {ω | 0 ≤ x + B ((k : ℝ≥0) * Δ) ω} :=
      measurableSet_le measurable_const (measurable_const.add (recenter_eval_past ht))
    have hE (a : ℝ) : MeasurableSet[brownianPast B (((k + 1 : ℕ) : ℝ≥0) * Δ)]
        (brownianTubeStepEvent (fun s ω ↦ B ((k : ℝ≥0) * Δ + s) ω - B ((k : ℝ≥0) * Δ) ω)
          Δ a (Real.sqrt Δ / 2) (4 * Real.sqrt Δ)) := by
      apply brownianTubeStepEvent_measurable
        (mΩ := brownianPast B (((k + 1 : ℕ) : ℝ≥0) * Δ))
        (fun ω ↦ ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const)
      intro s hs
      apply Measurable.sub (recenter_eval_past ?_) (recenter_eval_past ht)
      change (k : ℝ≥0) * Δ + s ≤ ((k + 1 : ℕ) : ℝ≥0) * Δ
      push_cast
      nlinarith [show (0 : ℝ≥0) ≤ Δ from zero_le]
    exact ((hA.inter hD).inter (hE _)).union ((hA.diff hD).inter (hE _))

theorem brownian_recentering_blocks_lower
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω))
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (x : ℝ) (k : ℕ) :
    (1 / 16 : ℝ) ^ k ≤ P.real (brownianRecenteringBlocks B Δ x k) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  induction k with
  | zero => simp [brownianRecenteringBlocks]
  | succ k ih =>
    let t : ℝ≥0 := (k : ℝ≥0) * Δ
    let A := brownianRecenteringBlocks B Δ x k
    let D := {ω | 0 ≤ x + B t ω}
    let S : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (t + s) ω - B t ω
    let E := fun a ↦ brownianTubeStepEvent S Δ a (Real.sqrt Δ / 2) (4 * Real.sqrt Δ)
    have hSc ω : Continuous (fun s ↦ S s ω) :=
      ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have hSm s : Measurable (S s) := (hBm _).sub (hBm _)
    have hAp : MeasurableSet[brownianPast B t] A :=
      brownianRecenteringBlocks_measurable_past hcont Δ x k
    have hDp : MeasurableSet[brownianPast B t] D :=
      measurableSet_le measurable_const (measurable_const.add (recenter_eval_past le_rfl))
    have hAm := brownianPast_le hBm t _ hAp
    have hDm := brownianPast_le hBm t _ hDp
    have hEm a : MeasurableSet (E a) := brownianTubeStepEvent_measurable hSc Δ (fun s _ ↦ hSm s) _ _ _
    have hprod (F : Set Ω) (hF : MeasurableSet[brownianPast B t] F) (a : ℝ) :
        P.real (F ∩ E a) = P.real F * P.real (E a) := by
      let mf := MeasurableSpace.comap (fun ω s ↦ S s ω) inferInstance
      have hEf : MeasurableSet[mf] (E a) := by
        apply brownianTubeStepEvent_measurable hSc Δ
        intro s _
        exact (measurable_pi_apply s).comp (comap_measurable (fun ω s ↦ S s ω))
      have hh := (hB.toIsPreBrownianReal.indepFun_shift t).meas_inter hEf hF
      rw [inter_comm]
      change (P (E a ∩ F)).toReal = _
      rw [hh, ENNReal.toReal_mul, mul_comm]
      rfl
    have hminus : (1 / 16 : ℝ) ≤ P.real (E (-Real.sqrt Δ / 2)) := by
      apply brownian_recenter_step_lower (hB.shift t) hSm hΔ
      rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
    have hplus : (1 / 16 : ℝ) ≤ P.real (E (Real.sqrt Δ / 2)) := by
      apply brownian_recenter_step_lower (hB.shift t) hSm hΔ
      rw [abs_of_nonneg (by positivity)]
    have hd : Disjoint ((A ∩ D) ∩ E (-Real.sqrt Δ / 2)) ((A \ D) ∩ E (Real.sqrt Δ / 2)) := by
      apply disjoint_left.mpr
      intro ω h₁ h₂
      exact h₂.1.2 h₁.1.2
    change _ ≤ P.real (((A ∩ D) ∩ E (-Real.sqrt Δ / 2)) ∪ ((A \ D) ∩ E (Real.sqrt Δ / 2)))
    rw [measureReal_union hd ((hAm.diff hDm).inter (hEm _)),
      hprod _ (hAp.inter hDp), hprod _ (hAp.diff hDp), pow_succ]
    have hsplit : P.real (A ∩ D) + P.real (A \ D) = P.real A := measureReal_inter_add_sdiff hDm
    calc
      _ ≤ P.real A * (1 / 16 : ℝ) := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = P.real (A ∩ D) * (1 / 16 : ℝ) + P.real (A \ D) * (1 / 16 : ℝ) := by rw [← hsplit]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hminus measureReal_nonneg)
        (mul_le_mul_of_nonneg_left hplus measureReal_nonneg)

omit mΩ in
/-- Every successful endpoint returns to the same small central interval;
the full continuous path stays within five times that interval's radius. -/
theorem brownianRecenteringBlocks_geometry
    {Δ : ℝ≥0} {x : ℝ} {k : ℕ} {ω : Ω}
    (hx : |x| ≤ Real.sqrt Δ) (hzero : B 0 ω = 0)
    (hω : ω ∈ brownianRecenteringBlocks B Δ x k) :
    |x + B ((k : ℝ≥0) * Δ) ω| ≤ Real.sqrt Δ ∧
      ∀ s ∈ Icc 0 ((k : ℝ≥0) * Δ), |x + B s ω| ≤ 5 * Real.sqrt Δ := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, hzero, add_zero]
    refine ⟨hx, ?_⟩
    intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 zero_le
    rw [hs0, hzero, add_zero]
    linarith [Real.sqrt_nonneg (Δ : ℝ)]
  | succ k ih =>
    have hm : ω ∈ brownianRecenteringBlocks B Δ x k := by
      rcases hω with h | h
      · exact h.1.1
      · exact h.1.1
    obtain ⟨hend, hpast⟩ := ih hm
    have htime : (((k + 1 : ℕ) : ℝ≥0) * Δ) = (k : ℝ≥0) * Δ + Δ := by push_cast; ring
    have hnew : |x + B (((k + 1 : ℕ) : ℝ≥0) * Δ) ω| ≤ Real.sqrt Δ := by
      rw [htime]
      have he := abs_le.mp hend
      rcases hω with h | h
      · have hs := h.2.1
        have hp : 0 ≤ x + B ((k : ℝ≥0) * Δ) ω := h.1.2
        apply abs_le.mpr
        constructor <;> linarith [hs.1, hs.2]
      · have hs := h.2.1
        have hp : x + B ((k : ℝ≥0) * Δ) ω < 0 := lt_of_not_ge h.1.2
        apply abs_le.mpr
        constructor <;> linarith [hs.1, hs.2]
    refine ⟨hnew, ?_⟩
    intro s hs
    by_cases hst : s ≤ (k : ℝ≥0) * Δ
    · exact hpast s ⟨zero_le, hst⟩
    · have ht : (k : ℝ≥0) * Δ ≤ s := le_of_not_ge hst
      have hdt : s - (k : ℝ≥0) * Δ ∈ Icc 0 Δ := by
        refine ⟨zero_le, tsub_le_iff_right.mpr ?_⟩
        simpa only [htime, add_comm] using hs.2
      have hlocal : |B s ω - B ((k : ℝ≥0) * Δ) ω| < 4 * Real.sqrt Δ := by
        rcases hω with h | h
        · simpa only [add_tsub_cancel_of_le ht] using h.2.2 _ hdt
        · simpa only [add_tsub_cancel_of_le ht] using h.2.2 _ hdt
      calc
        _ = |(x + B ((k : ℝ≥0) * Δ) ω) + (B s ω - B ((k : ℝ≥0) * Δ) ω)| := by congr 1; ring
        _ ≤ |x + B ((k : ℝ≥0) * Δ) ω| + |B s ω - B ((k : ℝ≥0) * Δ) ω| := abs_add_le _ _
        _ ≤ 5 * Real.sqrt Δ := by linarith

end Capacity
