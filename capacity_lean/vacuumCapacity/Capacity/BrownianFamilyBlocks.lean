import Capacity.BrownianFamilyMaximal
import Capacity.BrownianFamilyShift

/-! Quantitative whole-path control on successive deterministic vector
Brownian blocks. All conditional independence and block probabilities are
derived from the defining Gaussian Brownian law. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}

/-- A fresh vector path remains strictly below a squared-radius threshold. -/
theorem brownian_family_ball_lower (hB : IsBrownianFamily B P)
    (hBm : ∀ i t, Measurable (B i t)) (T : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    1 - Fintype.card ι * (T : ℝ) / b ≤
      P.real (brownianFamilySquareMaxEvent B T b)ᶜ := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  have hmax := brownian_family_square_maximal_bound_ae hB hBm T hb
  calc
    _ ≤ P.real univ - P.real (brownianFamilySquareMaxEvent B T b) := by
      simpa using sub_le_sub_left hmax 1
    _ ≤ P.real (univ \ brownianFamilySquareMaxEvent B T b) := le_measureReal_sdiff
    _ = _ := by
      congr 1
      ext ω
      simp

/-- A block of any positive duration succeeds with probability at least
`1-1/M` when its squared-radius budget is `M*dimension*duration`. -/
theorem brownian_family_ball_scaled_lower [Nonempty ι]
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    {T : ℝ≥0} (hT : 0 < T) {M : ℝ} (hM : 0 < M) :
    1 - 1 / M ≤ P.real (brownianFamilySquareMaxEvent B T
      (M * Fintype.card ι * (T : ℝ)))ᶜ := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have ht : (0 : ℝ) < T := hT
  have h := brownian_family_ball_lower hB hBm T (mul_pos (mul_pos hM hn) ht)
  have heq : Fintype.card ι * (T : ℝ) / (M * Fintype.card ι * T) = 1 / M := by
    field_simp
  rwa [heq] at h

/-- Successive vector increment blocks, each with a dimension-scaled
whole-path squared-radius budget. -/
def brownianFamilyBlocks (B : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (M : ℝ) : ℕ → Set Ω
  | 0 => univ
  | k + 1 => brownianFamilyBlocks B t M k ∩
      (brownianFamilySquareMaxEvent (fun i s ω ↦ B i (t k + s) ω - B i (t k) ω)
        (t (k + 1) - t k) (M * Fintype.card ι * ((t (k + 1) - t k : ℝ≥0) : ℝ)))ᶜ

omit mΩ [DecidableEq ι] in
/-- The block events use only the vector prefix through their final time. -/
theorem brownianFamilyBlocks_measurable_past
    (hcont : ∀ i ω, Continuous (fun s ↦ B i s ω))
    (t : ℕ → ℝ≥0) (ht : Monotone t) (M : ℝ) (k : ℕ) :
    MeasurableSet[brownianFamilyPast B (t k)] (brownianFamilyBlocks B t M k) := by
  induction k with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    have hkk : t k ≤ t (k + 1) := ht (Nat.le_succ k)
    apply MeasurableSet.inter ((brownianFamilyPast_mono hkk) _ ih)
    apply MeasurableSet.compl
    apply brownianFamilySquareMaxEvent_measurable
      (mΩ := brownianFamilyPast B (t (k + 1)))
      (fun i ω ↦ ((hcont i ω).comp (continuous_const.add continuous_id)).sub continuous_const)
    intro i s hs
    apply Measurable.sub (brownianFamilyPast_eval ?_ i) (brownianFamilyPast_eval hkk i)
    calc
      t k + s ≤ t k + (t (k + 1) - t k) := add_le_add le_rfl hs
      _ = t (k + 1) := add_tsub_cancel_of_le hkk

/-- The probabilities of the actual whole-path block events multiply.
Only deterministic times, M>=1, and standard vector Brownian data are inputs. -/
theorem brownian_family_blocks_lower [Nonempty ι]
    (hB : IsBrownianFamily B P) (hBm : ∀ i s, Measurable (B i s))
    (hcont : ∀ i ω, Continuous (fun s ↦ B i s ω))
    (t : ℕ → ℝ≥0) (ht : StrictMono t) {M : ℝ} (hM : 1 ≤ M) (k : ℕ) :
    (1 - 1 / M) ^ k ≤ P.real (brownianFamilyBlocks B t M k) := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hq : 0 ≤ 1 - 1 / M := sub_nonneg.mpr ((div_le_one hMpos).mpr hM)
  induction k with
  | zero => simp [brownianFamilyBlocks]
  | succ k ih =>
    let Δ := t (k + 1) - t k
    let S : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦ B i (t k + s) ω - B i (t k) ω
    let E := (brownianFamilySquareMaxEvent S Δ (M * Fintype.card ι * (Δ : ℝ)))ᶜ
    have hΔ : 0 < Δ := tsub_pos_iff_lt.mpr (ht (Nat.lt_succ_self k))
    have hSm i s : Measurable (S i s) := (hBm i _).sub (hBm i _)
    have hs : 1 - 1 / M ≤ P.real E :=
      brownian_family_ball_scaled_lower (hB.shift (t k)) hSm hΔ hMpos
    let mf := MeasurableSpace.comap (fun ω (q : ι × ℝ≥0) ↦ S q.1 q.2 ω) inferInstance
    have hEm : MeasurableSet[mf] E := by
      apply MeasurableSet.compl
      apply brownianFamilySquareMaxEvent_measurable
        (fun i ω ↦ ((hcont i ω).comp (continuous_const.add continuous_id)).sub continuous_const)
      intro i s _
      exact (measurable_pi_apply (i, s)).comp
        (comap_measurable (fun ω (q : ι × ℝ≥0) ↦ S q.1 q.2 ω))
    have hind := (hB.indep_future_past (mΩ := mΩ) (t k)).meas_inter hEm
      (brownianFamilyBlocks_measurable_past hcont t ht.monotone M k)
    have hprod : P.real (brownianFamilyBlocks B t M (k + 1)) =
        P.real (brownianFamilyBlocks B t M k) * P.real E := by
      rw [brownianFamilyBlocks, inter_comm]
      change (P (E ∩ brownianFamilyBlocks B t M k)).toReal = _
      rw [hind, ENNReal.toReal_mul, mul_comm]
      rfl
    rw [hprod, pow_succ]
    exact mul_le_mul ih hs hq measureReal_nonneg

/-- The block product bound for the original almost-surely continuous
family, without a pathwise regularity premise. -/
theorem brownian_family_blocks_lower_ae [Nonempty ι]
    (hB : IsBrownianFamily B P) (hBm : ∀ i s, Measurable (B i s))
    (t : ℕ → ℝ≥0) (ht : StrictMono t) {M : ℝ} (hM : 1 ≤ M) (k : ℕ) :
    (1 - 1 / M) ^ k ≤ P.real (brownianFamilyBlocks B t M k) := by
  obtain ⟨C, hC, hCm, hCc, heq⟩ := brownian_family_continuous_version hB hBm
  have hevents : brownianFamilyBlocks C t M k =ᵐ[P] brownianFamilyBlocks B t M k := by
    filter_upwards [heq] with ω hω
    have hmem : ∀ j, ω ∈ brownianFamilyBlocks C t M j ↔ ω ∈ brownianFamilyBlocks B t M j := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        simp only [brownianFamilyBlocks, mem_inter_iff, mem_compl_iff,
          brownianFamilySquareMaxEvent, mem_ofPred_eq, hω, ih]
    exact propext (hmem k)
  rw [← measureReal_congr hevents]
  exact brownian_family_blocks_lower hC hCm hCc t ht hM k

end Capacity
