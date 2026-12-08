import Capacity.PoissonWindowMean
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Upper occupancy tails of deterministic windows from the defining Poisson law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical
namespace Capacity

private theorem poisson_two_power_hasSum (r : ℝ≥0) :
    HasSum (fun n : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) * (2 : ℝ) ^ n)
      (Real.exp (r : ℝ)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (2 * (r : ℝ))).mul_left (Real.exp (-(r : ℝ)))
  have hv : Real.exp (-(r : ℝ)) * Real.exp (2 * (r : ℝ)) = Real.exp (r : ℝ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← Real.exp_eq_exp_ℝ, hv] at h
  have he : (fun n : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) * (2 : ℝ) ^ n) =
      fun n : ℕ => Real.exp (-(r : ℝ)) * ((2 * (r : ℝ)) ^ n / n.factorial) := by
    funext n
    rw [mul_pow]
    ring
  rw [he]
  exact h

theorem poisson_two_power_integrable (r : ℝ≥0) :
    Integrable (fun n : ℕ => (2 : ℝ) ^ n) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_eq_abs, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
    (poisson_two_power_hasSum r).summable

theorem poisson_two_power_integral (r : ℝ≥0) :
    ∫ n : ℕ, (2 : ℝ) ^ n ∂poissonMeasure r = Real.exp (r : ℝ) := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul] using (poisson_two_power_hasSum r).tsum_eq

theorem poisson_count_upper_tail (r : ℝ≥0) (N : ℕ) :
    poissonMeasure r {n : ℕ | N ≤ n} ≤
      ENNReal.ofReal (Real.exp ((r : ℝ) - N * Real.log 2)) := by
  have hi : Integrable (fun n : ℕ => (2 : ℝ) ^ n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      (poisson_two_power_hasSum r).summable
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := poissonMeasure r) (f := fun n : ℕ => (2 : ℝ) ^ n)
    (Filter.Eventually.of_forall (fun n => by positivity)) hi ((2 : ℝ) ^ N)
  rw [integral_poissonMeasure] at hm
  simp only [smul_eq_mul, (poisson_two_power_hasSum r).tsum_eq] at hm
  have hs : {n : ℕ | N ≤ n} ⊆ {n : ℕ | (2 : ℝ) ^ N ≤ 2 ^ n} :=
    fun n hn => pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  calc
    _ ≤ (poissonMeasure r).real {n : ℕ | (2 : ℝ) ^ N ≤ 2 ^ n} := measureReal_mono hs
    _ ≤ Real.exp (r : ℝ) / (2 : ℝ) ^ N :=
      (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hm)
    _ = _ := by rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem UnitPoissonCountLaw.window_count_upper_tail
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (M : PoissonWindow d) (N : ℕ) :
    μ {ω | N ≤ configurationCount M (config ω)} ≤
      ENNReal.ofReal (Real.exp ((volume M.1).toReal - N * Real.log 2)) := by
  rw [(hProcess.count_law M).measure_eq (.of_discrete)]
  simpa only [poissonWindowRate_coe] using poisson_count_upper_tail (poissonWindowRate M) N

theorem UnitPoissonCountLaw.window_count_upper_tail_quarter
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (M : PoissonWindow d) (N : ℕ)
    (hN : 4 * (volume M.1).toReal ≤ N) :
    μ {ω | N ≤ configurationCount M (config ω)} ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) / 4)) := by
  apply (hProcess.window_count_upper_tail M N).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ N by positivity)]

end Capacity
