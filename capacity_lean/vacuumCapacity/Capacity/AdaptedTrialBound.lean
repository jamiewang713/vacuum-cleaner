import Capacity.OpportunityFiltration
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Multiplicative lower-tail bounds for adapted trials. Conditional access is an
explicit premise of these probability lemmas; no access estimate for the cleaner is
asserted here. No independence of the trials is required. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity

/-- An event bound against every observation also bounds every nonnegative weight
measurable from those observations. -/
theorem lintegral_restrict_le_of_observation_bound {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) {m : MeasurableSpace Ω} (hm : m ≤ m₀) (E : Set Ω) (q : ℝ≥0∞)
    (hbound : ∀ B : Set Ω, MeasurableSet[m] B → μ (B ∩ E) ≤ q * μ B)
    {Z : Ω → ℝ≥0∞} (hZ : Measurable[m] Z) :
    ∫⁻ ω in E, Z ω ∂μ ≤ q * ∫⁻ ω, Z ω ∂μ := by
  have hmeas : (μ.restrict E).trim hm ≤ q • μ.trim hm := by
    apply Measure.le_iff.mpr
    intro B hB
    rw [trim_measurableSet_eq hm hB, Measure.restrict_apply (hm B hB),
      Measure.smul_apply, smul_eq_mul, trim_measurableSet_eq hm hB]
    exact hbound B hB
  calc
    _ = ∫⁻ ω, Z ω ∂(μ.restrict E).trim hm := (lintegral_trim hm hZ).symm
    _ ≤ ∫⁻ ω, Z ω ∂q • μ.trim hm := lintegral_mono' hmeas le_rfl
    _ = _ := by rw [lintegral_smul_measure, lintegral_trim hm hZ, smul_eq_mul]

def trialSuccessCount {Ω : Type*} (failure : ℕ → Set Ω) : ℕ → Ω → ℕ
  | 0, _ => 0
  | n + 1, ω => trialSuccessCount failure n ω + if ω ∈ failure n then 0 else 1

@[simp] theorem trialSuccessCount_zero {Ω : Type*} (failure : ℕ → Set Ω) (ω : Ω) :
    trialSuccessCount failure 0 ω = 0 := rfl

theorem trialSuccessCount_succ {Ω : Type*} (failure : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    trialSuccessCount failure (n + 1) ω =
      trialSuccessCount failure n ω + if ω ∈ failure n then 0 else 1 := rfl

theorem trialSuccessCount_eq_card {Ω : Type*} (failure : ℕ → Set Ω) (N : ℕ) (ω : Ω) :
    trialSuccessCount failure N ω = ((Finset.range N).filter (fun i => ω ∉ failure i)).card := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
      rw [trialSuccessCount_succ, ih, Finset.range_add_one, Finset.filter_insert]
      by_cases hω : ω ∈ failure N <;> simp [hω]

theorem measurable_trialSuccessCount {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (f : Filtration ℕ m₀) (failure : ℕ → Set Ω)
    (hf : ∀ n, MeasurableSet[f (n + 1)] (failure n)) (n : ℕ) :
    Measurable[f n] (trialSuccessCount failure n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      let : MeasurableSpace Ω := f (n + 1)
      have hp : Measurable (trialSuccessCount failure n) := ih.mono (f.mono (by omega)) le_rfl
      exact hp.add (Measurable.ite (hf n) measurable_const measurable_const)

def trialWeight {Ω : Type*} (failure : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (1 / 2) ^ trialSuccessCount failure n ω

theorem measurable_trialWeight {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (f : Filtration ℕ m₀) (failure : ℕ → Set Ω)
    (hf : ∀ n, MeasurableSet[f (n + 1)] (failure n)) (n : ℕ) :
    Measurable[f n] (trialWeight failure n) :=
  (measurable_of_countable (fun k : ℕ => (1 / 2 : ℝ≥0∞) ^ k)).comp
    (measurable_trialSuccessCount f failure hf n)

theorem trialWeight_succ {Ω : Type*} (failure : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    trialWeight failure (n + 1) ω =
      (1 / 2) * trialWeight failure n ω +
        (1 / 2) * (failure n).indicator (trialWeight failure n) ω := by
  classical
  by_cases hω : ω ∈ failure n
  · simp only [trialWeight, trialSuccessCount_succ, if_pos hω, Nat.add_zero,
      Set.indicator_of_mem hω]
    rw [← add_mul, ENNReal.add_halves, one_mul]
  · simp only [trialWeight, trialSuccessCount_succ, if_neg hω, pow_succ,
      Set.indicator_of_notMem hω, mul_zero, add_zero]
    exact mul_comm _ _

/-- Conditional failure at most q gives geometric decay of the success weight. -/
theorem adapted_trialWeight_integral_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (failure : ℕ → Set Ω) (hf : ∀ n, MeasurableSet[f (n + 1)] (failure n))
    (q : ℝ≥0∞)
    (hbound : ∀ n (B : Set Ω), MeasurableSet[f n] B → μ (B ∩ failure n) ≤ q * μ B)
    (N : ℕ) :
    ∫⁻ ω, trialWeight failure N ω ∂μ ≤ ((1 + q) / 2) ^ N := by
  induction N with
  | zero => simp [trialWeight]
  | succ N ih =>
      have hm := measurable_trialWeight f failure hf N
      have hm₀ := hm.mono (f.le N) le_rfl
      have hfail : MeasurableSet (failure N) := f.le (N + 1) _ (hf N)
      have hhalf : Measurable (fun ω => (1 / 2 : ℝ≥0∞) * trialWeight failure N ω) :=
        measurable_const.mul hm₀
      have hstep := lintegral_restrict_le_of_observation_bound μ (f.le N)
        (failure N) q (hbound N) hm
      calc
        _ = (1 / 2) * (∫⁻ ω, trialWeight failure N ω ∂μ) +
            (1 / 2) * ∫⁻ ω in failure N, trialWeight failure N ω ∂μ := by
          simp_rw [trialWeight_succ]
          rw [lintegral_add_left hhalf,
            lintegral_const_mul _ hm₀,
            lintegral_const_mul _ (hm₀.indicator hfail), lintegral_indicator hfail]
        _ ≤ (1 / 2) * (∫⁻ ω, trialWeight failure N ω ∂μ) +
            (1 / 2) * (q * ∫⁻ ω, trialWeight failure N ω ∂μ) := by gcongr
        _ = ((1 + q) / 2) * ∫⁻ ω, trialWeight failure N ω ∂μ := by
          simp only [div_eq_mul_inv]
          ring
        _ ≤ ((1 + q) / 2) * ((1 + q) / 2) ^ N := by gcongr
        _ = _ := (pow_succ' _ _).symm

/-- A lower tail with the multiplicative dependence on the conditional failure bound. -/
theorem adapted_trialSuccessCount_lower_tail {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (failure : ℕ → Set Ω) (hf : ∀ n, MeasurableSet[f (n + 1)] (failure n))
    (q : ℝ≥0∞)
    (hbound : ∀ n (B : Set Ω), MeasurableSet[f n] B → μ (B ∩ failure n) ≤ q * μ B)
    (N k : ℕ) :
    μ {ω | trialSuccessCount failure N ω ≤ k} ≤
      (2 : ℝ≥0∞) ^ k * ((1 + q) / 2) ^ N := by
  have hhalf0 : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hhalfTop : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hm := (measurable_trialWeight f failure hf N).mono (f.le N) le_rfl
  calc
    _ ≤ μ {ω | (1 / 2 : ℝ≥0∞) ^ k ≤ trialWeight failure N ω} := by
      apply measure_mono
      intro ω hω
      exact pow_le_pow_of_le_one (a := (1 / 2 : ℝ≥0∞)) (by positivity) (by norm_num) hω
    _ ≤ (∫⁻ ω, trialWeight failure N ω ∂μ) / (1 / 2 : ℝ≥0∞) ^ k :=
      meas_ge_le_lintegral_div hm.aemeasurable (pow_ne_zero k hhalf0) (ENNReal.pow_ne_top hhalfTop)
    _ ≤ ((1 + q) / 2) ^ N / (1 / 2 : ℝ≥0∞) ^ k := by
      gcongr
      exact adapted_trialWeight_integral_le μ f failure hf q hbound N
    _ = _ := by simp only [div_eq_mul_inv, one_mul, ENNReal.inv_pow, inv_inv, mul_comm]

theorem trial_factor_exp_bound {α : ℝ} (hα : α ≤ 1) (N k : ℕ) :
    (2 : ℝ≥0∞) ^ k * ((1 + ENNReal.ofReal (1 - α)) / 2) ^ N ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) - α * N / 2)) := by
  have hbase0 : 0 ≤ 1 - α / 2 := by linarith
  have hb : ENNReal.ofReal (1 - α / 2) = (1 + ENNReal.ofReal (1 - α)) / 2 := by
    rw [show 1 - α / 2 = (1 + (1 - α)) / 2 by ring,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_add (by norm_num) (by linarith)]
    norm_num
  rw [← hb, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_pow hbase0, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have htwo : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc
      _ ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num)
        (by have := Real.add_one_le_exp (1 : ℝ); linarith) k
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  have hbase : (1 - α / 2) ^ N ≤ Real.exp (-α / 2) ^ N :=
    pow_le_pow_left₀ hbase0 (by have := Real.add_one_le_exp (-α / 2); linarith) N
  calc
    _ ≤ Real.exp (k : ℝ) * Real.exp (-α / 2) ^ N :=
      mul_le_mul htwo hbase (pow_nonneg hbase0 N) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- No independence is used: the failure bound is tested against every past event. -/
theorem adapted_trialSuccessCount_exp_tail {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (failure : ℕ → Set Ω) (hf : ∀ n, MeasurableSet[f (n + 1)] (failure n))
    {α : ℝ} (hα : α ≤ 1)
    (hbound : ∀ n (B : Set Ω), MeasurableSet[f n] B →
      μ (B ∩ failure n) ≤ ENNReal.ofReal (1 - α) * μ B)
    (N k : ℕ) :
    μ {ω | trialSuccessCount failure N ω ≤ k} ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) - α * N / 2)) :=
  (adapted_trialSuccessCount_lower_tail μ f failure hf _ hbound N k).trans
    (trial_factor_exp_bound hα N k)

theorem adapted_trialSuccessCount_tail_of_budget {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (failure : ℕ → Set Ω) (hf : ∀ n, MeasurableSet[f (n + 1)] (failure n))
    {α : ℝ} (hα : α ≤ 1)
    (hbound : ∀ n (B : Set Ω), MeasurableSet[f n] B →
      μ (B ∩ failure n) ≤ ENNReal.ofReal (1 - α) * μ B)
    (N k : ℕ) {u : ℝ} (hbudget : 2 * ((k : ℝ) + u) ≤ α * N) :
    μ {ω | trialSuccessCount failure N ω ≤ k} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  apply (adapted_trialSuccessCount_exp_tail μ f failure hf hα hbound N k).trans
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

/-- Convert a conditional lower bound on success to the failure bound used above. -/
theorem failure_bound_of_success_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {B A : Set Ω} (hA : MeasurableSet A)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (haccess : ENNReal.ofReal α * μ B ≤ μ (B ∩ A)) :
    μ (B ∩ Aᶜ) ≤ ENNReal.ofReal (1 - α) * μ B := by
  have hsum : ENNReal.ofReal (1 - α) + ENNReal.ofReal α = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hα0]
    simp
  apply (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B))).mp
  calc
    _ ≤ μ (B ∩ Aᶜ) + μ (B ∩ A) := add_le_add le_rfl haccess
    _ = μ B := by simpa only [← Set.sdiff_eq] using measure_sdiff_add_inter B hA
    _ = _ := by rw [← add_mul, hsum, one_mul]

end Capacity
