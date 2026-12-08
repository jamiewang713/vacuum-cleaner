import Capacity.TwoStepConcentration
import Capacity.PoissonFirstJumpIsotropy
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Smoothing a volume-dominated subprobability by a symmetric increment law.
An L2 argument reduces its concentration to the already proved two-step
bound. This applies to the unnormalized finite part of an entrance law. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

def addAverage {d : ℕ} (ν : Measure (Space d)) (f : Space d → ℝ≥0∞)
    (x : Space d) : ℝ≥0∞ := ∫⁻ y, f (x + y) ∂ν

theorem measurable_addAverage {d : ℕ} (ν : Measure (Space d)) [SFinite ν]
    {f : Space d → ℝ≥0∞} (hf : Measurable f) : Measurable (addAverage ν f) := by
  exact (show Measurable (fun p : Space d × Space d => f (p.1 + p.2)) by
    fun_prop).lintegral_prod_right'

/-- The adjoint identity for averaging translates, with no finiteness or
integrability requirement on the two nonnegative functions. -/
theorem addAverage_adjoint {d : ℕ} (ν : Measure (Space d)) [SFinite ν]
    {f g : Space d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, addAverage ν f x * g x) =
      ∫⁻ x, f x * ∫⁻ y, g (x - y) ∂ν := by
  calc
    _ = ∫⁻ x, (∫⁻ y, f (x + y) * g x ∂ν) ∂volume := by
      apply lintegral_congr
      intro x
      exact (lintegral_mul_const _ (hf.comp (by fun_prop))).symm
    _ = ∫⁻ y, (∫⁻ x, f (x + y) * g x ∂volume) ∂ν := by
      exact lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ y, (∫⁻ x, f x * g (x - y) ∂volume) ∂ν := by
      apply lintegral_congr
      intro y
      have h := (measurePreserving_add_right (volume : Measure (Space d)) y).lintegral_comp
        (hf.mul (hg.comp (measurable_id.sub_const y)))
      simpa only [Pi.mul_apply, Function.comp_def, id_eq, add_sub_cancel_right] using h
    _ = ∫⁻ x, (∫⁻ y, f x * g (x - y) ∂ν) ∂volume := by
      exact lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
      apply lintegral_congr
      intro x
      exact lintegral_const_mul _ (hg.comp (measurable_const.sub measurable_id))

theorem addAverage_sub_eq_add {d : ℕ} (ν : Measure (Space d))
    (hsym : ν.map (fun x => -x) = ν) {f : Space d → ℝ≥0∞}
    (hf : Measurable f) (x : Space d) :
    (∫⁻ y, f (x - y) ∂ν) = addAverage ν f x := by
  have h := lintegral_map (show Measurable (fun y => f (x + y)) by fun_prop)
    (show Measurable (fun y : Space d => -y) by fun_prop) (μ := ν)
  rw [hsym] at h
  simpa only [addAverage, sub_eq_add_neg] using h.symm

theorem addAverage_addAverage {d : ℕ} (ν : Measure (Space d)) [SFinite ν]
    {f : Space d → ℝ≥0∞} (hf : Measurable f) (x : Space d) :
    addAverage ν (addAverage ν f) x = addAverage (ν ∗ ν) f x := by
  unfold addAverage
  rw [Measure.lintegral_conv (show Measurable (fun y => f (x + y)) by fun_prop)]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro z
  rw [add_assoc]

theorem addAverage_energy {d : ℕ} (ν : Measure (Space d)) [SFinite ν]
    (hsym : ν.map (fun x => -x) = ν) {f : Space d → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, addAverage ν f x ^ 2) = ∫⁻ x, f x * addAverage (ν ∗ ν) f x := by
  simp_rw [pow_two]
  rw [addAverage_adjoint ν hf (measurable_addAverage ν hf)]
  apply lintegral_congr
  intro x
  rw [addAverage_sub_eq_add ν hsym (measurable_addAverage ν hf), addAverage_addAverage ν hf]

theorem addAverage_indicator {d : ℕ} (ν : Measure (Space d))
    {F : Set (Space d)} (hF : MeasurableSet F) (x : Space d) :
    addAverage ν (F.indicator (fun _ => 1)) x = ν ((fun y => x + y) ⁻¹' F) := by
  unfold addAverage
  have heq : (fun y => F.indicator (fun _ => (1 : ℝ≥0∞)) (x + y)) =
      ((fun y => x + y) ⁻¹' F).indicator (fun _ => 1) := by
    funext y
    by_cases hy : x + y ∈ F <;> simp [hy]
  rw [heq, lintegral_indicator_const (hF.preimage (by fun_prop)), one_mul]

theorem lintegral_sq_le_scaled_volume {d : ℕ} (η : Measure (Space d))
    {m : ℝ≥0∞} (hη : η ≤ m • volume) (hmass : η univ ≤ m)
    {g : Space d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂η) ≤ m * (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) := by
  have hholder : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq η hholder hg.aemeasurable
    (measurable_const.aemeasurable : AEMeasurable (fun _ : Space d => (1 : ℝ≥0∞)) η)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have hi : (∫⁻ x, g x ^ (2 : ℝ) ∂η) ≤ m * ∫⁻ x, g x ^ 2 := by
    have hi := lintegral_mono' hη (le_refl (fun x => g x ^ (2 : ℝ)))
    simpa only [lintegral_smul_measure, smul_eq_mul, ENNReal.rpow_two] using hi
  apply h.trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow hi (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (ENNReal.rpow_le_rpow hmass (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans_eq _)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ = (m ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ)) * (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) := by ring
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num

/-- A symmetric two-step concentration estimate gives smoothing against any
volume-dominated subprobability. In particular there is no normalization by
the mass of a finite entrance. -/
theorem mixed_convolution_concentration {d : ℕ} (η ν : Measure (Space d))
    [SFinite η] [SFinite ν] {m : ℝ≥0∞} (hη : η ≤ m • volume) (hmass : η univ ≤ m)
    (hsym : ν.map (fun x => -x) = ν) {a b : ℝ≥0∞}
    (hconv : ∀ F : Set (Space d), MeasurableSet F → (ν ∗ ν) F ≤ a * volume F + b)
    {F : Set (Space d)} (hF : MeasurableSet F) :
    (η ∗ ν) F ≤ m * (volume F * (a * volume F + b)) ^ (1 / 2 : ℝ) := by
  let f : Space d → ℝ≥0∞ := F.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hF
  have hfirst : (η ∗ ν) F = ∫⁻ x, addAverage ν f x ∂η := by
    rw [← lintegral_indicator_one hF]
    change (∫⁻ x, f x ∂η ∗ ν) = _
    rw [Measure.lintegral_conv hf]
    rfl
  rw [hfirst]
  apply (lintegral_sq_le_scaled_volume η hη hmass (measurable_addAverage ν hf)).trans
  apply mul_le_mul' le_rfl
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [addAverage_energy ν hsym hf]
  have hbound (x : Space d) : addAverage (ν ∗ ν) f x ≤ a * volume F + b := by
    rw [addAverage_indicator _ hF]
    have h := hconv ((fun y => x + y) ⁻¹' F) (hF.preimage (by fun_prop))
    rwa [measure_preimage_add volume x F] at h
  calc
    _ ≤ ∫⁻ x, f x * (a * volume F + b) :=
      lintegral_mono (fun x => mul_le_mul' le_rfl (hbound x))
    _ = _ := by
      rw [lintegral_mul_const _ hf]
      simp only [f, lintegral_indicator_const hF, one_mul]

/-- Any subsequent independent increment preserves a bound depending only
on the target volume; the first measure may be a subprobability. -/
theorem convolution_preserves_target_volume_bound {d : ℕ} (η ν : Measure (Space d))
    [SFinite η] [IsProbabilityMeasure ν] (q : ℝ≥0∞ → ℝ≥0∞)
    (hη : ∀ F : Set (Space d), MeasurableSet F → η F ≤ q (volume F))
    {F : Set (Space d)} (hF : MeasurableSet F) :
    (η ∗ ν) F ≤ q (volume F) := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) hF,
    Measure.prod_apply_symm (hF.preimage (by fun_prop))]
  calc
    _ ≤ ∫⁻ _y, q (volume F) ∂ν := by
      apply lintegral_mono
      intro y
      have h := hη ((fun x => x + y) ⁻¹' F) (hF.preimage (by fun_prop))
      rwa [measure_preimage_add_right volume y F] at h
    _ = _ := by simp

end Capacity
