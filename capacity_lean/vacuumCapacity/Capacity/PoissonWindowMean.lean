import Capacity.PoissonRegionIndependence

/-! Expected occupancy of a bounded deterministic window, directly from
the defining Poisson count law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical
namespace Capacity

theorem poisson_lintegral_natCast (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r = ENNReal.ofReal (r : ℝ) := by
  let w : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial)
  have hsum : ∑' n, w n = 1 := by
    have h := measure_univ (μ := poissonMeasure r)
    simpa only [poissonMeasure, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, w] using h
  have hstep (n : ℕ) : w (n + 1) * (n + 1 : ℕ) = ENNReal.ofReal (r : ℝ) * w n := by
    dsimp only [w]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  rw [poissonMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  change ∑' n, w n * n = _
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, mul_zero, zero_add, hstep]
  rw [ENNReal.tsum_mul_left, hsum, mul_one]

theorem UnitPoissonCountLaw.lintegral_configurationCount
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (M : PoissonWindow d) :
    ∫⁻ ω, (configurationCount M (config ω) : ℝ≥0∞) ∂μ = volume M.1 := by
  rw [(hProcess.count_law M).lintegral_comp (Measurable.aemeasurable (measurable_of_countable _)),
    poisson_lintegral_natCast, poissonWindowRate_coe,
    ENNReal.ofReal_toReal (poissonWindow_volume_ne_top M)]

end Capacity
