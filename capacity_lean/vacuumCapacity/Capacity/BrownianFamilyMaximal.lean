import Capacity.BrownianFamilyMartingale
import Capacity.BrownianExitMoments

/-! A maximal estimate for the squared vector Brownian radius. The
dimension enters once, through the quadratic-variation rate. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}

/-- A threshold on squared Euclidean radius, reached at any time up to T. -/
def brownianFamilySquareMaxEvent (B : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (b : ℝ) : Set Ω :=
  {ω | ∃ s ∈ Icc 0 T, b ≤ ∑ i, (B i s ω) ^ 2}

omit [DecidableEq ι] in
theorem brownianFamilySquareMaxEvent_measurable
    (hcont : ∀ i ω, Continuous (fun t ↦ B i t ω)) (T : ℝ≥0)
    (hBm : ∀ i t, t ≤ T → Measurable (B i t)) (b : ℝ) :
    MeasurableSet (brownianFamilySquareMaxEvent B T b) := by
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  have h := measurable_exists_ge_compact (K := Icc (0 : ℝ≥0) T)
    (fun t ω ↦ ∑ i, (B i t ω) ^ 2)
    (fun ω ↦ continuous_finsetSum _ fun i _ ↦ ((hcont i ω).comp continuous_subtype_val).pow 2)
    (fun t ↦ Finset.measurable_sum _ fun i _ ↦ (hBm i t t.2.2).pow_const 2) b
  simpa only [brownianFamilySquareMaxEvent, Subtype.exists, exists_prop] using h

/-- The full-vector maximal bound `P(sup |B|^2 >= b) <= card(i)*T/b`.
It is derived by stopping the squared-radius martingale at its first exit,
and includes an exit exactly at T. -/
theorem brownian_family_square_maximal_bound
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (hcont : ∀ i ω, Continuous (fun t ↦ B i t ω))
    (T : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    P.real (brownianFamilySquareMaxEvent B T b) ≤ Fintype.card ι * (T : ℝ) / b := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let S : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, (B i t ω) ^ 2
  let τ := brownianIntervalExit S b (2 * b) T
  let A := brownianFamilySquareMaxEvent B T b
  have hSc ω : Continuous (fun t ↦ S t ω) :=
    continuous_finsetSum _ fun i _ ↦ (hcont i ω).pow 2
  have hSm t : Measurable (S t) := Finset.measurable_sum _ fun i _ ↦ (hBm i t).pow_const 2
  have hSn t ω : 0 ≤ S t ω := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hA : MeasurableSet A := brownianFamilySquareMaxEvent_measurable hcont T (fun i t _ ↦ hBm i t) b
  have hpast t : brownianPast S t ≤ brownianFamilyPast B t := by
    let : MeasurableSpace Ω := brownianFamilyPast B t
    have hm : Measurable (fun ω (s : Iic t) ↦ S s ω) := by
      apply measurable_pi_lambda
      intro s
      exact Finset.measurable_sum _ fun i _ ↦ (brownianFamilyPast_eval s.2 i).pow_const 2
    exact hm.comap_le
  have hτ : IsStoppingTime (brownianFamilyFiltration hBm)
      (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    intro t
    have h := hpast t _ (brownianIntervalExit_stopping hSc b (2 * b) T t)
    change MeasurableSet[brownianFamilyPast B t] {ω | (τ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    simpa only [WithTop.coe_le_coe] using h
  have hτm : Measurable τ := brownianIntervalExit_measurable hSm hSc b (2 * b) T
  have hτi : Integrable (fun ω ↦ (τ ω : ℝ)) P := by
    apply Integrable.of_bound (NNReal.continuous_coe.measurable.comp hτm).aestronglyMeasurable T
    exact ae_of_all _ fun ω ↦ by
      change ‖(τ ω : ℝ)‖ ≤ (T : ℝ)
      rw [Real.norm_of_nonneg (τ ω).coe_nonneg]
      exact_mod_cast brownianIntervalExit_le (B := S) b (2 * b) T ω
  have hz : ∀ᵐ ω ∂P, ∀ i, B i 0 ω = 0 := ae_all_iff.mpr
    (fun i ↦ (hB.coordinate i).toIsPreBrownianReal.eval_zero_ae_eq_zero)
  obtain ⟨hMi, hmean⟩ := continuous_martingale_bounded_optional
    (brownian_family_square_norm_martingale hB hBm)
    (ae_of_all _ fun ω ↦ (hSc ω).sub (continuous_const.mul NNReal.continuous_coe))
    τ hτ ⌈T⌉₊ (fun ω ↦ (brownianIntervalExit_le (B := S) b (2 * b) T ω).trans (Nat.le_ceil T))
  have hSi : Integrable (fun ω ↦ S (τ ω) ω) P := by
    have hi := hMi.add (hτi.const_mul (Fintype.card ι : ℝ))
    change Integrable (fun ω ↦ (S (τ ω) ω - Fintype.card ι * (τ ω : ℝ)) +
      Fintype.card ι * (τ ω : ℝ)) P at hi
    simpa only [sub_add_cancel] using hi
  have hzero : (∫ ω, S 0 ω - Fintype.card ι * ((0 : ℝ≥0) : ℝ) ∂P) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with ω hω
    simp [S, hω]
  change (∫ ω, S (τ ω) ω - Fintype.card ι * (τ ω : ℝ) ∂P) = _ at hmean
  rw [hzero, integral_sub hSi (hτi.const_mul _), integral_const_mul] at hmean
  have hSiMean : (∫ ω, S (τ ω) ω ∂P) = Fintype.card ι * ∫ ω, (τ ω : ℝ) ∂P :=
    sub_eq_zero.mp hmean
  have hpoint : ∀ᵐ ω ∂P, A.indicator (fun _ ↦ b) ω ≤ S (τ ω) ω := by
    filter_upwards [hz] with ω hω
    by_cases ha : ω ∈ A
    · rw [indicator_of_mem ha]
      have hstart : b + S 0 ω ∈ Ioo 0 (2 * b) := by
        simpa [S, hω] using (show b ∈ Ioo 0 (2 * b) from ⟨hb, by linarith⟩)
      by_cases hlt : τ ω < T
      · obtain hl | hr := brownianIntervalExit_terminal_boundary hSc b (2 * b) T ω hstart hlt
        · change b + S (τ ω) ω = 0 at hl
          linarith [hSn (τ ω) ω]
        · change b + S (τ ω) ω = 2 * b at hr
          linarith
      · have heq : τ ω = T := le_antisymm (brownianIntervalExit_le b (2 * b) T ω)
          (le_of_not_gt hlt)
        obtain ⟨s, hs, hsb⟩ := ha
        have hout : b + S s ω ∉ Ioo 0 (2 * b) := by
          intro hin
          change b ≤ S s ω at hsb
          linarith [hin.2]
        have hle : τ ω ≤ s := hittingBtwn_le_of_mem hs.1 hs.2 hout
        have hsT : s = T := le_antisymm hs.2 (heq ▸ hle)
        change b ≤ S s ω at hsb
        simpa only [heq, hsT] using hsb
    · rw [indicator_of_notMem ha]
      exact hSn _ _
  have hi := integral_mono_ae ((integrable_const b).indicator hA) hSi hpoint
  rw [integral_indicator_const _ hA, smul_eq_mul, hSiMean] at hi
  have ht : (∫ ω, (τ ω : ℝ) ∂P) ≤ (T : ℝ) := by
    calc
      _ ≤ ∫ _ : Ω, (T : ℝ) ∂P := integral_mono hτi (integrable_const _)
        (fun ω ↦ by exact_mod_cast brownianIntervalExit_le (B := S) b (2 * b) T ω)
      _ = _ := by simp
  apply (le_div_iff₀ hb).mpr
  exact hi.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

/-- The maximal estimate for the original almost-surely continuous
version; exceptional paths add no hypothesis. -/
theorem brownian_family_square_maximal_bound_ae
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (T : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    P.real (brownianFamilySquareMaxEvent B T b) ≤ Fintype.card ι * (T : ℝ) / b := by
  obtain ⟨C, hC, hCm, hCc, heq⟩ := brownian_family_continuous_version hB hBm
  have hevents : brownianFamilySquareMaxEvent C T b =ᵐ[P]
      brownianFamilySquareMaxEvent B T b := by
    filter_upwards [heq] with ω hω
    change (∃ s ∈ Icc 0 T, b ≤ ∑ i, (C i s ω) ^ 2) =
      (∃ s ∈ Icc 0 T, b ≤ ∑ i, (B i s ω) ^ 2)
    simp only [hω]
  rw [← measureReal_congr hevents]
  exact brownian_family_square_maximal_bound hC hCm hCc T hb

end Capacity
