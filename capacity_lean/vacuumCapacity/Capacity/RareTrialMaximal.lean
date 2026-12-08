import Capacity.ActiveTrialMaximal

/-! Upper tails for adapted rare events, including all finite horizons.
Only bounds against past events are used; the trials need not be independent. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace Capacity

theorem measurable_activeTrialCount {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Set Ω) (N : ℕ) (hE : ∀ n < N, MeasurableSet (E n)) :
    Measurable (activeTrialCount E N) := by
  change Measurable (fun ω : Ω => activeTrialCount E N ω)
  simp only [activeTrialCount, Finset.card_filter]
  exact Finset.measurable_sum _ (fun n hn =>
    measurable_const.ite (hE n (Finset.mem_range.mp hn)) measurable_const)

def rareTrialFactor {Ω : Type*} (E : ℕ → Set Ω) (a : ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((if ω ∈ E n then a else 0) - Real.log 2))

theorem rareTrialFactor_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : ℕ → Set Ω) (a : ℝ) (n : ℕ) {B : Set Ω}
    (hE : MeasurableSet (E n))
    (hbound : μ (B ∩ E n) ≤ ENNReal.ofReal (Real.exp (-a)) * μ B) :
    ∫⁻ ω in B, rareTrialFactor E a n ω ∂μ ≤ μ B := by
  have heq : (∫⁻ ω in B, rareTrialFactor E a n ω ∂μ) =
      ENNReal.ofReal (Real.exp (a - Real.log 2)) * μ (B ∩ E n) +
        ENNReal.ofReal (Real.exp (-Real.log 2)) * μ (B ∩ (E n)ᶜ) := by
    have hf : rareTrialFactor E a n = (E n).piecewise
        (fun _ => ENNReal.ofReal (Real.exp (a - Real.log 2)))
        (fun _ => ENNReal.ofReal (Real.exp (-Real.log 2))) := by
      funext ω
      by_cases h : ω ∈ E n <;> simp [rareTrialFactor, h]
    rw [hf, lintegral_piecewise hE]
    simp only [lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply hE, Measure.restrict_apply hE.compl, inter_comm]
  have hcancel : ENNReal.ofReal (Real.exp (a - Real.log 2)) *
      ENNReal.ofReal (Real.exp (-a)) = (1 / 2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show a - Real.log 2 + -a = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hhalf : ENNReal.ofReal (Real.exp (-Real.log 2)) = (1 / 2 : ℝ≥0∞) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [heq]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (a - Real.log 2)) *
        (ENNReal.ofReal (Real.exp (-a)) * μ B) +
        ENNReal.ofReal (Real.exp (-Real.log 2)) * μ B :=
      add_le_add (mul_le_mul' le_rfl hbound) (mul_le_mul' le_rfl (measure_mono inter_subset_left))
    _ = _ := by rw [← mul_assoc, hcancel, hhalf, ← add_mul, ENNReal.add_halves, one_mul]

theorem rareTrialFactor_product {Ω : Type*} (E : ℕ → Set Ω) (a : ℝ) (N : ℕ) (ω : Ω) :
    factorProduct (rareTrialFactor E a) N ω =
      ENNReal.ofReal (Real.exp (a * activeTrialCount E N ω - (N : ℝ) * Real.log 2)) := by
  have hcount (n : ℕ) : activeTrialCount E (n + 1) ω =
      activeTrialCount E n ω + if ω ∈ E n then 1 else 0 := by
    by_cases h : ω ∈ E n <;> simp [activeTrialCount, Finset.range_add_one, Finset.filter_insert, h]
  induction N with
  | zero => simp [factorProduct, activeTrialCount]
  | succ N ih =>
      rw [factorProduct, ih, rareTrialFactor, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, hcount]
      congr 2
      by_cases h : ω ∈ E N <;> simp only [h, if_true, if_false, Nat.cast_add,
        Nat.cast_one, Nat.cast_zero] <;> ring

theorem rare_trial_count_maximal {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet[f (n + 1)] (E n)) (a u : ℝ)
    (hbound : ∀ n B, MeasurableSet[f n] B →
      μ (B ∩ E n) ≤ ENNReal.ofReal (Real.exp (-a)) * μ B) :
    μ {ω | ∃ N : ℕ, u ≤ a * activeTrialCount E N ω - (N : ℝ) * Real.log 2} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  have hF (n : ℕ) : Measurable[f (n + 1)] (rareTrialFactor E a n) := by
    unfold rareTrialFactor
    exact (((measurable_const.ite (hE n) measurable_const).sub measurable_const).exp).ennreal_ofReal
  have h := factorProduct_maximal_bound μ f (rareTrialFactor E a) hF
    (fun n B hB => rareTrialFactor_lintegral_le μ E a n (f.le _ _ (hE n)) (hbound n B hB))
    (c := ENNReal.ofReal (Real.exp u)) (by positivity) ENNReal.ofReal_ne_top
  refine le_trans (measure_mono ?_) (h.trans_eq ?_)
  · rintro ω ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rw [rareTrialFactor_product]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hN)
  · rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos u), one_div]

theorem rare_trial_count_tail {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet[f (n + 1)] (E n)) {a : ℝ} (ha : 0 ≤ a)
    (hbound : ∀ n B, MeasurableSet[f n] B →
      μ (B ∩ E n) ≤ ENNReal.ofReal (Real.exp (-a)) * μ B) (N k : ℕ) :
    μ {ω | k ≤ activeTrialCount E N ω} ≤
      ENNReal.ofReal (Real.exp ((N : ℝ) * Real.log 2 - a * k)) := by
  have h := rare_trial_count_maximal μ f E hE a (a * k - (N : ℝ) * Real.log 2) hbound
  refine le_trans (measure_mono ?_) (h.trans_eq ?_)
  · intro ω hω
    refine ⟨N, ?_⟩
    have hk : (k : ℝ) ≤ activeTrialCount E N ω := by exact_mod_cast hω
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hk ha) _
  · congr 2
    ring

end Capacity
