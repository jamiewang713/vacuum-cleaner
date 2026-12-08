import Capacity.BrownianTubeStep

/-! Uniform quantitative short blocks on a compact range of positive
durations. The subdivision is selected using deterministic inequalities;
no Brownian probability estimate is introduced as a premise. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Capacity

/-- A sufficiently fine square subdivision satisfies the two quantitative
conditions used for every duration in the compact time range. -/
theorem brownian_tube_subdivision_parameters
    {lo hi : ℝ≥0} (hlo : 0 < lo)
    {ε u M : ℝ} (hε : 0 < ε) (hu : 0 < u) :
    ∃ N : ℕ, 0 < N ∧
      M + ε ≤ (N : ℝ) * Real.sqrt lo ∧
      (hi : ℝ) * Real.sqrt hi ≤ gaussianUnitDensityFloor * ε * u ^ 2 * N := by
  have hsl : 0 < Real.sqrt lo := Real.sqrt_pos.mpr hlo
  have hc : 0 < gaussianUnitDensityFloor * ε * u ^ 2 := by
    exact mul_pos (mul_pos gaussianUnitDensityFloor_pos hε) (sq_pos_of_pos hu)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max ((M + ε) / Real.sqrt lo)
    ((hi : ℝ) * Real.sqrt hi / (gaussianUnitDensityFloor * ε * u ^ 2))))
  have h1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have h2 : (M + ε) / Real.sqrt lo ≤ (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN.le
  have h3 : (hi : ℝ) * Real.sqrt hi / (gaussianUnitDensityFloor * ε * u ^ 2) ≤ (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN.le
  refine ⟨N, by exact_mod_cast (lt_trans zero_lt_one h1),
    (div_le_iff₀ hsl).mp h2, ?_⟩
  simpa only [mul_comm] using (div_le_iff₀ hc).mp h3

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- One block in the selected square subdivision has a uniform, strictly
positive lower bound. All extra premises below are numerical scale conditions,
and `brownian_tube_subdivision_parameters` proves that they can be met. -/
theorem brownian_tube_subdivision_lower
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {lo hi T : ℝ≥0} (hlo : 0 < lo) (hloT : lo ≤ T) (hThi : T ≤ hi)
    {ε u M v : ℝ} (hε : 0 < ε) (hu : 0 < u) (hv : |v| ≤ M)
    {N : ℕ} (hN : 0 < N)
    (hnear : M + ε ≤ (N : ℝ) * Real.sqrt lo)
    (herror : (hi : ℝ) * Real.sqrt hi ≤ gaussianUnitDensityFloor * ε * u ^ 2 * N) :
    gaussianUnitDensityFloor * ε / ((N : ℝ) * Real.sqrt hi) ≤
      P.real (brownianTubeStepEvent B (T / (N : ℝ≥0) ^ 2)
        (v / (N : ℝ) ^ 2) (ε / (N : ℝ) ^ 2) u) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNn : (0 : ℝ≥0) < N := by exact_mod_cast hN
  have hT : 0 < T := hlo.trans_le hloT
  have hhi : 0 < hi := hT.trans_le hThi
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hshi : 0 < Real.sqrt hi := Real.sqrt_pos.mpr hhi
  have hc := gaussianUnitDensityFloor_pos
  have hsqrt : Real.sqrt ((T / (N : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) = Real.sqrt T / N := by
    rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, Real.sqrt_div T.coe_nonneg,
      Real.sqrt_sq_eq_abs, abs_of_pos hNr]
  have hblock : 0 < T / (N : ℝ≥0) ^ 2 := by positivity
  have hr : 0 < ε / (N : ℝ) ^ 2 := by positivity
  have hnear' : |v / (N : ℝ) ^ 2| + ε / (N : ℝ) ^ 2 ≤
      Real.sqrt ((T / (N : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hNr), ← add_div, hsqrt]
    apply (div_le_div_iff₀ (sq_pos_of_pos hNr) hNr).mpr
    have hle : M + ε ≤ (N : ℝ) * Real.sqrt T :=
      hnear.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hloT) hNr.le)
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add_right hv ε) hNr.le,
      mul_le_mul_of_nonneg_right hle hNr.le]
  have h := brownian_tube_step_lower hB hBm hblock hr hu hnear'
  rw [hsqrt, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast] at h
  have hend : 2 * (gaussianUnitDensityFloor * ε / ((N : ℝ) * Real.sqrt hi)) ≤
      2 * (ε / (N : ℝ) ^ 2) * gaussianUnitDensityFloor / (Real.sqrt T / N) := by
    have hmon : gaussianUnitDensityFloor * ε / ((N : ℝ) * Real.sqrt hi) ≤
        gaussianUnitDensityFloor * ε / ((N : ℝ) * Real.sqrt T) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hThi) hNr.le)
    calc
      _ ≤ 2 * (gaussianUnitDensityFloor * ε / ((N : ℝ) * Real.sqrt T)) :=
        mul_le_mul_of_nonneg_left hmon (by norm_num)
      _ = _ := by field_simp
  have herr : (T : ℝ) / (N : ℝ) ^ 2 / u ^ 2 ≤
      gaussianUnitDensityFloor * ε / ((N : ℝ) * Real.sqrt hi) := by
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hle : (T : ℝ) * Real.sqrt hi ≤ gaussianUnitDensityFloor * ε * u ^ 2 * N :=
      (mul_le_mul_of_nonneg_right (show (T : ℝ) ≤ hi from hThi)
        (Real.sqrt_nonneg _)).trans herror
    nlinarith [mul_le_mul_of_nonneg_right hle hNr.le]
  linarith

end Capacity
