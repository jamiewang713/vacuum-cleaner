import Capacity.UnitSphereNet
import Capacity.TruncatedPoissonSubgaussian
import Capacity.ShortExcursionReference

/-! Dimension-exponential norm concentration for the truncated reference walk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Classical

namespace Capacity

theorem subgaussian_norm_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Space d)
    {c : ℝ≥0} (hsg : ∀ e : Space d, ‖e‖ = 1 → HasSubgaussianMGF (fun ω => ⟪e, Y ω⟫) c μ)
    {R : ℝ} (hR : 0 < R) :
    μ.real {ω | R ≤ ‖Y ω‖} ≤ (5 : ℝ) ^ d * Real.exp (-R ^ 2 / (8 * c)) := by
  obtain ⟨s, hcard, hunit, hnet⟩ := exists_unit_projection_net d
  have hsub : {ω | R ≤ ‖Y ω‖} ⊆ ⋃ e ∈ s, {ω | R / 2 ≤ ⟪e, Y ω⟫} := by
    intro ω hω
    change R ≤ ‖Y ω‖ at hω
    have hn : Y ω ≠ 0 := by intro h; simp [h] at hω; linarith
    obtain ⟨e, he, hproj⟩ := hnet (Y ω) hn
    exact mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, (by dsimp; linarith)⟩⟩
  calc
    _ ≤ μ.real (⋃ e ∈ s, {ω | R / 2 ≤ ⟪e, Y ω⟫}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ e ∈ s, μ.real {ω | R / 2 ≤ ⟪e, Y ω⟫} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _e ∈ s, Real.exp (-R ^ 2 / (8 * c)) := by
      apply Finset.sum_le_sum
      intro e he
      have h := (hsg e (hunit e he)).measure_ge_le (by positivity : 0 ≤ R / 2)
      convert h using 1 <;> congr 1 <;> ring
    _ = (s.card : ℝ) * Real.exp (-R ^ 2 / (8 * c)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le

theorem finitePartialSum_product_law {d n : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : Fin n => ν)).map (fun x => finitePartialSum x n) = iidSumLaw ν n := by
  have h := iidReferencePathLaw_centered_endpoint ν (0 : Space d) n
  rw [iidReferencePathLaw_eq_product_map, Measure.map_map (by fun_prop)
    (measurable_finiteIncrementPath 0 n)] at h
  simpa only [Function.comp_def, finiteIncrementPath, zero_add, sub_zero] using h

theorem UnitPoissonCountLaw.truncated_iidSum_norm_sq_tail
    {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (hk : 0 < k) {ρ C : ℝ} (hρ : 0 ≤ ρ) (hρd : ρ ^ 2 ≤ d)
    (hC : 0 < C) :
    (iidSumLaw (truncatedFirstJumpLaw μ config ρ) k).real
      {y | C * d * k < ‖y‖ ^ 2} ≤ (5 : ℝ) ^ d * Real.exp (-C * d / 8) := by
  have := hProcess.truncatedFirstJumpLaw_probability ρ
  have := iidSumLaw_probability (truncatedFirstJumpLaw μ config ρ) k
  let ν := truncatedFirstJumpLaw μ config ρ
  let κ := Measure.pi (fun _ : Fin k => ν)
  have hmap := finitePartialSum_product_law (n := k) ν
  have hprob := congrArg (fun θ : Measure (Space d) => θ {y | C * d * k < ‖y‖ ^ 2}) hmap
  rw [Measure.map_apply (measurable_finitePartialSum k k)
    (measurableSet_lt measurable_const (by fun_prop))] at hprob
  have hpositive : 0 < C * (d : ℝ) * k := mul_pos (mul_pos hC (by positivity)) (by positivity)
  have h := subgaussian_norm_tail κ (fun x => finitePartialSum x k)
    (fun e he => iid_unit_projection_subgaussian ν e
      (hProcess.truncated_projection_subgaussian hd hρ hρd he))
    (Real.sqrt_pos.mpr hpositive)
  have hsub : {x : Fin k → Space d | C * d * k < ‖finitePartialSum x k‖ ^ 2} ⊆
      {x | Real.sqrt (C * d * k) ≤ ‖finitePartialSum x k‖} := by
    intro x hx
    exact (Real.sqrt_le_left (norm_nonneg _)).mpr hx.le
  have hh := (measureReal_mono (μ := κ) hsub).trans h
  have hexp : -(Real.sqrt (C * (d : ℝ) * k)) ^ 2 / (8 * (k : ℝ≥0)) = -C * d / 8 := by
    rw [Real.sq_sqrt hpositive.le]
    simp only [NNReal.coe_natCast]
    field_simp
  rw [hexp] at hh
  simp only [preimage_ofPred_eq] at hprob
  simpa only [Measure.real, κ, hprob] using hh

theorem UnitPoissonCountLaw.truncated_reference_norm_failure_le
    {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) {ρ C : ℝ} (hρ : 0 ≤ ρ) (hρd : ρ ^ 2 ≤ d)
    (hC : 0 < C) (z : Space d) :
    (iidReferencePathLaw (truncatedFirstJumpLaw μ config ρ) z n).real
      (shortNormFailure z C n) ≤ (n : ℝ) * 5 ^ d * Real.exp (-C * d / 8) := by
  have := hProcess.truncatedFirstJumpLaw_probability ρ
  let ν := truncatedFirstJumpLaw μ config ρ
  have := iidReferencePathLaw_probability ν z n
  let κ := iidReferencePathLaw ν z n
  have hm (k : ℕ) (hk : k ≤ n) : κ.real {v | C * d * k < ‖v k - z‖ ^ 2} =
      (iidSumLaw ν k).real {y | C * d * k < ‖y‖ ^ 2} := by
    have h := congrArg (fun θ : Measure (Space d) => θ {y | C * d * k < ‖y‖ ^ 2})
      (iidReferencePathLaw_centered_eval ν z hk)
    rw [Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))] at h
    exact congrArg ENNReal.toReal h
  have hzero : κ.real {v | C * d * (0 : ℕ) < ‖v 0 - z‖ ^ 2} = 0 := by
    rw [hm 0 (Nat.zero_le _)]
    simp [iidSumLaw, Measure.real]
  have heq : shortNormFailure z C n = ⋃ k ∈ Finset.range (n + 1),
      {v : Path d | C * d * k < ‖v k - z‖ ^ 2} := by
    ext v
    simp only [shortNormFailure, mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    constructor <;> rintro ⟨k, hk, hv⟩ <;> exact ⟨k, by omega, hv⟩
  rw [heq]
  apply (measureReal_biUnion_finset_le _ _).trans
  rw [Finset.sum_range_succ']
  rw [hzero, add_zero]
  calc
    _ ≤ ∑ _k ∈ Finset.range n, (5 : ℝ) ^ d * Real.exp (-C * d / 8) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [hm (k + 1) (by simpa using Finset.mem_range.mp hk)]
      exact hProcess.truncated_iidSum_norm_sq_tail hd (by omega) hρ hρd hC
    _ = _ := by simp [mul_assoc]

end Capacity
