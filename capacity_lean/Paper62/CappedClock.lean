import Paper62.ClockDeviation

/-! Truncation of nonnegative independent holding times in Section 5. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace Capacity.Paper62

/-- The mean removed by capping a holding time is at most its rms times the
square root of the probability that the cap is exceeded. -/
theorem clock_cap_bias {S : Type*} [MeasurableSpace S] {η : Measure S} [IsProbabilityMeasure η]
    (H : S → ℝ) (hm : Measurable H) (nonneg : ∀ s, 0 ≤ H s) (mem : MemLp H 2 η)
    {L : ℝ} (hL : 0 ≤ L) :
    |(∫ s, H s ∂η) - ∫ s, min (H s) L ∂η| ≤
      (eLpNorm H 2 η).toReal * Real.sqrt (η.real {s | L < H s}) := by
  let C (s : S) := min (H s) L
  let A := {s | L < H s}
  have mA : MeasurableSet A := measurableSet_lt measurable_const hm
  have hi : Integrable H η := mem.integrable (by norm_num)
  have pos (s : S) : 0 ≤ C s := le_min (nonneg s) hL
  have ci : Integrable C η := Integrable.of_bound (hm.min measurable_const).aestronglyMeasurable L
    (ae_of_all _ fun s => by rw [Real.norm_of_nonneg (pos s)]; exact min_le_right _ _)
  have comp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=η.restrict A)
    (by norm_num : (1:ℝ≥0∞) ≤ 2) hm.aestronglyMeasurable
  rw [Measure.restrict_apply_univ] at comp
  norm_num only [ENNReal.toReal_one,ENNReal.toReal_ofNat,show 1/(1:ℝ)-1/2=1/2 by norm_num] at comp
  have upper : eLpNorm (A.indicator H) 1 η ≤ eLpNorm H 2 η * η A^(1/2:ℝ) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict mA]
    exact comp.trans (mul_le_mul' (eLpNorm_restrict_le _ _ _ _) le_rfl)
  have realBound := ENNReal.toReal_mono (ENNReal.mul_ne_top mem.2.ne (by finiteness)) upper
  rw [toReal_eLpNorm (hm.indicator mA).aestronglyMeasurable,lpNorm_one_eq_integral_norm
    (hm.indicator mA).aestronglyMeasurable,ENNReal.toReal_mul,← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow] at realBound
  change |(∫ s, H s ∂η) - ∫ s, C s ∂η| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (integral_mono ci hi fun _ => min_le_left _ _)),← integral_sub hi ci]
  apply (integral_mono (hi.sub ci) (hi.indicator mA).norm ?_).trans realBound
  intro s
  change H s-C s ≤ ‖A.indicator H s‖
  by_cases bad : L < H s
  · rw [indicator_of_mem (s:=A) bad,Real.norm_of_nonneg (nonneg s)]
    exact sub_le_self _ (pos s)
  · rw [indicator_of_notMem (s:=A) bad,norm_zero]
    simp [C,min_eq_left (le_of_not_gt bad)]

/-- Cap the independent holding times, center at their capped mean and then
restore the true mean at every prefix. -/
theorem capped_clock_deviation_tail {S : Type*} [MeasurableSpace S] {η : Measure S} [IsProbabilityMeasure η]
    (H : S → ℝ) (hm : Measurable H) (nonneg : ∀ s, 0 ≤ H s)
    {L p : ℝ} (hL : 0 < L) (p₂ : 2 ≤ p) {k n : ℕ} (hk : 0 < k) (kn : k ≤ n)
    (logSize : 2*Real.log (2*n) ≤ p) {u : ℝ}
    (bias : (k:ℝ)*|(∫ s, H s ∂η)-∫ s, min (H s) L ∂η| ≤ u) :
    let M := Measure.pi (fun _ : Fin k => η)
    M {w | Real.exp 1*(8*L*Real.sqrt k*Real.sqrt p)+u <
      clockDeviation (fun i => H (w i)) (∫ s, H s ∂η)} ≤
      (k:ℝ≥0∞)*η {s | L < H s}+ENNReal.ofReal (Real.exp (-p)) := by
  intro M
  let C (s : S) := min (H s) L
  let m := ∫ s, H s ∂η
  let a := ∫ s, C s ∂η
  let K := 8*L*Real.sqrt k*Real.sqrt p
  have ppos : 0 < p := by linarith
  have Kpos : 0 < K := by dsimp [K]; positivity
  have mc : Measurable C := hm.min measurable_const
  have size : eLpNorm C (.ofReal p) η ≤ .ofReal L := by
    apply (eLpNorm_le_of_ae_bound (μ:=η) (C:=L) ?_).trans_eq (by simp)
    apply ae_of_all
    intro s
    rw [Real.norm_of_nonneg (show 0 ≤ C s from le_min (nonneg s) hL.le)]
    exact min_le_right _ _
  let D (w : Fin k → S) := clockDeviation (fun i => C (w i)) a
  have mD : Measurable D := (measurable_clockDeviation a).comp
    (measurable_pi_lambda _ fun i => mc.comp (measurable_pi_apply i))
  have lp := iid_clock_deviation_Lp C mc p₂ hL.le size (hk.trans_le kn) kn logSize
  have tail := exp_tail_of_Lp (f:=D) mD.aestronglyMeasurable ppos Kpos lp
  let A := {s | L < H s}
  have mA : MeasurableSet A := measurableSet_lt measurable_const hm
  have allBad : M (⋃ i : Fin k, (fun w : Fin k → S => w i) ⁻¹' A) ≤ k*η A := by
    apply (measure_iUnion_fintype_le ..).trans_eq
    have eq (i : Fin k) : M ((fun w : Fin k → S => w i) ⁻¹' A) = η A :=
      (measurePreserving_eval (fun _ : Fin k => η) i).measure_preimage mA.nullMeasurableSet
    simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (measure_mono (t := (⋃ i : Fin k, (fun w : Fin k → S => w i) ⁻¹' A) ∪ {w | Real.exp 1*K < ‖D w‖}) ?_).trans
    ((measure_union_le ..).trans (add_le_add allBad tail))
  intro w large
  by_cases bad : w ∈ ⋃ i : Fin k, (fun w : Fin k → S => w i) ⁻¹' A
  · exact Or.inl bad
  right
  have same (i : Fin k) : H (w i) = C (w i) := (min_eq_left (le_of_not_gt fun h => bad (mem_iUnion.mpr ⟨i,h⟩))).symm
  have compare : clockDeviation (fun i => H (w i)) m ≤ D w+u := by
    apply Finset.sup'_le
    intro j hj
    have jk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have dis : ‖(j:ℝ)*a-j*m‖ ≤ u := by
      rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg j),abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr jk) (abs_nonneg _)).trans bias
    rw [funext same]
    have decomp := dist_triangle (exitPrefixSum (fun i => C (w i)) j) ((j:ℝ)*a) ((j:ℝ)*m)
    simp only [dist_eq_norm] at decomp
    exact decomp.trans (add_le_add (Finset.le_sup' (fun t => ‖exitPrefixSum (fun i => C (w i)) t-(t:ℝ)*a‖) hj) dis)
  change Real.exp 1*K+u < clockDeviation (fun i => H (w i)) m at large
  exact (lt_of_add_lt_add_right (lt_of_lt_of_le large compare)).trans_le (Real.le_norm_self _)

end Capacity.Paper62
