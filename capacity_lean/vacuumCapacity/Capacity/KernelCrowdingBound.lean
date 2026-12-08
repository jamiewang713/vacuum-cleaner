import Capacity.KernelCrowding

/-! The two inequalities of the kernel crowding lemma, including its actual time window
and suprema. They are proved for the translated path family from H1. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Capacity.Parameters

variable {d : ℕ}

def crowdingTimes (p : Parameters d) : Finset ℕ :=
  (Finset.range (⌊p.r ^ 2 / 2⌋₊ + 1)).filter (fun t => p.L ^ (1 / 3 : ℝ) ≤ (t : ℝ))

def kernelCrowding (p : Parameters d) (law : FreshLaw d) (U : ℝ) : ℝ≥0∞ :=
  ⨆ (E : Set (Space d)) (_ : E ⊆ p.localBall) (_ : volume E ≤ ENNReal.ofReal U)
    (k : GridIndex d), ∑ t ∈ p.crowdingTimes, p.integratedCellKernel law E t k

theorem r_sq_half_lt_T (p : Parameters d) (hp : p.AdmissibleScales) :
    p.r ^ 2 / 2 < p.T := by
  have hT : 0 < p.T := (Real.exp_pos _).trans hp.2.1
  have hR : 0 ≤ p.R := by unfold R; positivity
  have hr : 0 < p.r := (Real.exp_pos _).trans_le hp.2.2.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from by have := hp.1; omega)
  have hrR : p.r ≤ p.R := hp.2.2.2.1.trans (div_le_self hR hd1)
  have hsquares : p.r ^ 2 ≤ p.R ^ 2 := by nlinarith
  have hRsq : p.R ^ 2 = p.T / 4 := by
    unfold R
    rw [div_pow, Real.sq_sqrt hT.le]
    norm_num
  rw [hRsq] at hsquares
  linarith

theorem crowdingTimes_valid (p : Parameters d) (hp : p.AdmissibleScales)
    {t : ℕ} (ht : t ∈ p.crowdingTimes) : 1 ≤ t ∧ (t : ℝ) < p.T := by
  have hparts := Finset.mem_filter.mp ht
  have htupper : t ≤ ⌊p.r ^ 2 / 2⌋₊ := by
    have := Finset.mem_range.mp hparts.1
    omega
  have hL : 1 < p.L := by
    have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from by have := hp.1; omega)
    exact (Real.one_lt_exp_iff.mpr (by positivity)).trans_le (p.exp_half_dim_le_L hp)
  have hroot : 1 < p.L ^ (1 / 3 : ℝ) := Real.one_lt_rpow hL (by norm_num)
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le (by linarith) hparts.2
  have htNat : 0 < t := by exact_mod_cast htpos
  refine ⟨htNat, ?_⟩
  have htbound : (t : ℝ) ≤ p.r ^ 2 / 2 :=
    (by exact_mod_cast htupper : (t : ℝ) ≤ (⌊p.r ^ 2 / 2⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  exact htbound.trans_lt (p.r_sq_half_lt_T hp)

theorem crowding_time_series_le (p : Parameters d) (hp : p.AdmissibleScales)
    {U : ℝ} (hU : 0 < U) :
    (∑ t ∈ p.crowdingTimes, min 1 (U * timeDecay d t)) ≤
      5 * U ^ (2 / ((d : ℝ) - 2 * p.xi)) := by
  have hsub : p.crowdingTimes ⊆ Finset.Ico 1 (⌊p.r ^ 2 / 2⌋₊ + 1) := by
    intro t ht
    exact Finset.mem_Ico.mpr ⟨(p.crowdingTimes_valid hp ht).1,
      Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩
  calc
    _ ≤ ∑ t ∈ Finset.Ico 1 (⌊p.r ^ 2 / 2⌋₊ + 1), min 1 (U * timeDecay d t) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro t _ _
      exact le_min (by norm_num) (mul_nonneg hU.le (by unfold timeDecay; positivity))
    _ = ∑ n ∈ Finset.range ⌊p.r ^ 2 / 2⌋₊,
        min 1 (U * ((n + 1 : ℕ) : ℝ) ^ (-((d : ℝ) / 2 - 1 / (100 * (d : ℝ))))) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [timeDecay, Nat.add_comm]
    _ ≤ _ := kernel_series_capacity_exponent (by exact_mod_cast hp.1) hU _

theorem kernelCrowding_le_series (p : Parameters d) (hp : p.AdmissibleScales)
    (μ : Measure (Path d)) [IsProbabilityMeasure μ] {C U : ℝ}
    (hH1 : H1 (translatedFreshLaw μ) p.T C) :
    p.kernelCrowding (translatedFreshLaw μ) U ≤
      ENNReal.ofReal (cellKernelConstant C * p.delta ^ d) *
        ∑ t ∈ p.crowdingTimes, ENNReal.ofReal (min 1 (U * timeDecay d t)) := by
  apply iSup_le
  intro E
  apply iSup_le
  intro _
  apply iSup_le
  intro hE
  apply iSup_le
  intro k
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have hvalid := p.crowdingTimes_valid hp ht
  exact p.integratedCellKernel_min_le hp μ hH1 hE hvalid.1 hvalid.2 k

/-- Lemma 11, with a universal explicit coefficient times max(1,C_H1).
No cell-kernel comparison or crowding estimate is a premise of this theorem. -/
theorem kernelCrowding_bound (p : Parameters d) (hp : p.AdmissibleScales)
    (μ : Measure (Path d)) [IsProbabilityMeasure μ] {C U : ℝ}
    (hH1 : H1 (translatedFreshLaw μ) p.T C) (hU : 0 < U) :
    p.kernelCrowding (translatedFreshLaw μ) U ≤
      ENNReal.ofReal (5 * cellKernelConstant C * p.delta ^ d *
        U ^ (2 / ((d : ℝ) - 2 * p.xi))) := by
  have hδ := p.delta_pos_of_admissible hp
  have hC : 0 ≤ cellKernelConstant C := le_trans (by norm_num) (cellKernelConstant_ge_one C)
  calc
    _ ≤ ENNReal.ofReal (cellKernelConstant C * p.delta ^ d) *
        ∑ t ∈ p.crowdingTimes, ENNReal.ofReal (min 1 (U * timeDecay d t)) :=
      p.kernelCrowding_le_series hp μ hH1
    _ = ENNReal.ofReal (cellKernelConstant C * p.delta ^ d) *
        ENNReal.ofReal (∑ t ∈ p.crowdingTimes, min 1 (U * timeDecay d t)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun t _ =>
        le_min (by norm_num) (mul_nonneg hU.le (by unfold timeDecay; positivity)))]
    _ ≤ ENNReal.ofReal (cellKernelConstant C * p.delta ^ d) *
        ENNReal.ofReal (5 * U ^ (2 / ((d : ℝ) - 2 * p.xi))) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (p.crowding_time_series_le hp hU)) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (show 0 ≤ cellKernelConstant C * p.delta ^ d by positivity)]
      congr 1
      ring

end Capacity.Parameters
