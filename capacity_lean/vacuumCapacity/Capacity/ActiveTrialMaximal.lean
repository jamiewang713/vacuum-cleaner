import Capacity.MultiplicativeMaximal

/-! All-time control of the number of active trials by their successes.
The conditional failure premise is discharged from the Poisson law in the
local-jump application; it is not a new model assumption.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace Capacity

def activeTrialCount {Ω : Type*} (A : ℕ → Set Ω) (N : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range N).filter (fun n => ω ∈ A n)).card

def activeTrialFactor {Ω : Type*} (A E : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if ω ∈ A n then (if ω ∈ E n then 4 / 3 else 2 / 3) else 1

theorem activeTrialFactor_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A E : ℕ → Set Ω) (n : ℕ) {B : Set Ω}
    (hA : MeasurableSet (A n)) (hE : MeasurableSet (E n))
    (hfail : μ (B ∩ A n ∩ E n) ≤ (1 / 2 : ℝ≥0∞) * μ (B ∩ A n)) :
    ∫⁻ ω in B, activeTrialFactor A E n ω ∂μ ≤ μ B := by
  have heq : (∫⁻ ω in B, activeTrialFactor A E n ω ∂μ) =
      (4 / 3 : ℝ≥0∞) * μ (B ∩ A n ∩ E n) +
      (2 / 3 : ℝ≥0∞) * μ (B ∩ A n ∩ (E n)ᶜ) + μ (B ∩ (A n)ᶜ) := by
    change (∫⁻ ω in B, (A n).piecewise
      ((E n).piecewise (fun _ => (4 / 3 : ℝ≥0∞)) (fun _ => 2 / 3)) (fun _ => 1) ω ∂μ) = _
    rw [lintegral_piecewise hA, lintegral_piecewise hE]
    simp only [lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply (hA.inter hE), Measure.restrict_apply (hA.inter hE.compl),
      Measure.restrict_apply hE,
      Measure.restrict_apply hA.compl, Measure.restrict_apply hE.compl, one_mul,
      inter_comm, inter_left_comm]
  have hsplit : μ (B ∩ A n ∩ E n) + μ (B ∩ A n ∩ (E n)ᶜ) = μ (B ∩ A n) := by
    simpa only [Set.sdiff_eq, inter_assoc] using measure_inter_add_sdiff (μ := μ) (B ∩ A n) hE
  have hsplitA : μ (B ∩ A n) + μ (B ∩ (A n)ᶜ) = μ B := by
    simpa only [Set.sdiff_eq] using measure_inter_add_sdiff (μ := μ) B hA
  rw [heq, show (4 / 3 : ℝ≥0∞) = 2 / 3 + 2 / 3 by rw [ENNReal.div_add_div_same]; norm_num, add_mul]
  calc
    _ = (2 / 3 : ℝ≥0∞) * (μ (B ∩ A n ∩ E n) + μ (B ∩ A n ∩ (E n)ᶜ)) +
        (2 / 3 : ℝ≥0∞) * μ (B ∩ A n ∩ E n) + μ (B ∩ (A n)ᶜ) := by ring
    _ ≤ (2 / 3 : ℝ≥0∞) * μ (B ∩ A n) +
        (2 / 3 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * μ (B ∩ A n)) + μ (B ∩ (A n)ᶜ) := by
      rw [hsplit]
      gcongr
    _ = μ B := by
      rw [← mul_assoc, ← add_mul]
      have hcoeff : (2 / 3 : ℝ≥0∞) + (2 / 3) * (1 / 2) = 1 := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]
      rw [hcoeff, one_mul]
      exact hsplitA

theorem activeTrialFactor_product {Ω : Type*} (A E : ℕ → Set Ω) (N : ℕ) (ω : Ω) :
    factorProduct (activeTrialFactor A E) N ω = ENNReal.ofReal
      (Real.exp (Real.log (4 / 3) * activeTrialCount A N ω -
        Real.log 2 * activeTrialCount (fun n => A n \ E n) N ω)) := by
  have hcount (S : ℕ → Set Ω) (n : ℕ) : activeTrialCount S (n + 1) ω =
      activeTrialCount S n ω + if ω ∈ S n then 1 else 0 := by
    by_cases hS : ω ∈ S n <;> simp [activeTrialCount, Finset.range_add_one, Finset.filter_insert, hS]
  induction N with
  | zero => simp [factorProduct, activeTrialCount]
  | succ N ih =>
    rw [factorProduct, ih, hcount, hcount]
    by_cases hA : ω ∈ A N <;> by_cases hE : ω ∈ E N
    all_goals
      simp only [activeTrialFactor, hA, hE, mem_sdiff, not_true_eq_false,
        not_false_eq_true, and_self, and_false, false_and, if_true, if_false,
        Nat.cast_add, Nat.cast_one, add_zero]
    · have he : Real.log (4 / 3) * ((activeTrialCount A N ω : ℝ) + 1) -
          Real.log 2 * activeTrialCount (fun n => A n \ E n) N ω =
          (Real.log (4 / 3) * activeTrialCount A N ω -
            Real.log 2 * activeTrialCount (fun n => A n \ E n) N ω) + Real.log (4 / 3) := by ring
      rw [he, Real.exp_add _ (Real.log (4 / 3)),
        Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3), ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
      norm_num
    · have he : Real.log (4 / 3) * ((activeTrialCount A N ω : ℝ) + 1) -
          Real.log 2 * ((activeTrialCount (fun n => A n \ E n) N ω : ℝ) + 1) =
          (Real.log (4 / 3) * activeTrialCount A N ω -
            Real.log 2 * activeTrialCount (fun n => A n \ E n) N ω) +
          (Real.log (4 / 3) - Real.log 2) := by ring
      have hlogexp : Real.exp (Real.log (4 / 3) - Real.log 2) = (2 / 3 : ℝ) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3),
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [he, Real.exp_add _ (Real.log (4 / 3) - Real.log 2), hlogexp,
        ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
      norm_num
    · simp
    · simp

theorem active_trials_success_count_maximal {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (A E : ℕ → Set Ω) (hA : ∀ n, MeasurableSet[f n] (A n))
    (hE : ∀ n, MeasurableSet[f (n + 1)] (E n))
    (hfail : ∀ n B, MeasurableSet[f n] B →
      μ (B ∩ A n ∩ E n) ≤ (1 / 2 : ℝ≥0∞) * μ (B ∩ A n)) (u : ℝ) :
    μ {ω | ∃ N : ℕ,
      4 * (activeTrialCount (fun n => A n \ E n) N ω : ℝ) + 4 * u ≤
        (activeTrialCount A N ω : ℝ)} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  have hF (n : ℕ) : Measurable[f (n + 1)] (activeTrialFactor A E n) := by
    exact Measurable.ite (f.mono (Nat.le_succ n) _ (hA n))
      (Measurable.ite (hE n) measurable_const measurable_const) measurable_const
  have hb (n : ℕ) (B : Set Ω) (hB : MeasurableSet[f n] B) :
      ∫⁻ ω in B, activeTrialFactor A E n ω ∂μ ≤ μ B :=
    activeTrialFactor_lintegral_le μ A E n (f.le n _ (hA n))
      (f.le (n + 1) _ (hE n)) (hfail n B hB)
  have htail := factorProduct_maximal_bound μ f (activeTrialFactor A E) hF hb
    (c := ENNReal.ofReal (Real.exp u)) (by positivity) ENNReal.ofReal_ne_top
  have hlog : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    norm_num at h
    exact h
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  calc
    _ ≤ μ {ω | ∃ N, ENNReal.ofReal (Real.exp u) ≤ factorProduct (activeTrialFactor A E) N ω} := by
      apply measure_mono
      rintro ω ⟨N, hN⟩
      refine ⟨N, ?_⟩
      rw [activeTrialFactor_product]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hlog (show 0 ≤ (activeTrialCount A N ω : ℝ) by positivity),
        mul_le_mul_of_nonneg_right hlog2
          (show 0 ≤ (activeTrialCount (fun n => A n \ E n) N ω : ℝ) by positivity)]
    _ ≤ 1 / ENNReal.ofReal (Real.exp u) := htail
    _ = _ := by rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos u), one_div]

end Capacity
