import Capacity.AvoidanceDecay

/-! H1 avoidance for a multiple of the time-dependent clearance radius.
The multiplier is deterministic. Its d-th power is retained in the estimate.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace Capacity

theorem H1.transition_scaled_clearance_le {d : ℕ} (hd : 0 < d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < T) (u : Space d)
    [IsProbabilityMeasure (law u)] (A : Set (Space d)) {B : ℝ} (hB : 1 ≤ B) :
    transitionLaw law t u
      (cthickening (B * (t : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) A) ≤
      ENNReal.ofReal (B ^ d) * (ENNReal.ofReal (thickeningKernelConstant d) *
        ENNReal.ofReal C * volume (cthickening (Real.sqrt d) A) *
          ENNReal.ofReal ((t : ℝ) ^ (-avoidanceExponent d))) := by
  let s := (t : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))
  have hs : 1 ≤ s := Real.one_le_rpow (by exact_mod_cast ht) (by positivity)
  have hBs : 1 ≤ B * s := one_le_mul_of_one_le_of_one_le hB hs
  have hD : 0 ≤ thickeningKernelConstant d := by unfold thickeningKernelConstant; positivity
  have hcount := ENNReal.ofReal_le_ofReal (thickening_cover_count_le (d := d) hBs)
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hD, mul_pow,
    ENNReal.ofReal_mul (show 0 ≤ B ^ d by positivity)] at hcount
  have hprod : ENNReal.ofReal (s ^ d) * ENNReal.ofReal (timeDecay d t) =
      ENNReal.ofReal ((t : ℝ) ^ (-avoidanceExponent d)) := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ s ^ d by positivity)]
    exact congrArg ENNReal.ofReal (clearance_power_mul_timeDecay hd ht)
  calc
    _ ≤ (((⌊2 * (B * s + 2 * Real.sqrt d)⌋₊ + 1) ^ d : ℕ) *
        (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t))) *
          volume (cthickening (Real.sqrt d) A) :=
      hH1.transition_cthickening_le hd ht htT u A (by positivity)
    _ ≤ (ENNReal.ofReal (thickeningKernelConstant d) *
        (ENNReal.ofReal (B ^ d) * ENNReal.ofReal (s ^ d)) *
          (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t))) *
            volume (cthickening (Real.sqrt d) A) := by gcongr
    _ = ENNReal.ofReal (B ^ d) * (ENNReal.ofReal (thickeningKernelConstant d) *
        ENNReal.ofReal C * volume (cthickening (Real.sqrt d) A) *
          (ENNReal.ofReal (s ^ d) * ENNReal.ofReal (timeDecay d t))) := by ring
    _ = _ := by rw [hprod]

theorem H1.late_scaled_clearance_failure_le {d : ℕ} (hd : 3 < d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    (u : Space d) [IsProbabilityMeasure (law u)] (A : Set (Space d))
    {B : ℝ} (hB : 1 ≤ B) {N M : ℕ} (hN : 0 < N)
    (hT : ((N + M : ℕ) : ℝ) < T) :
    law u {v | ∃ i ∈ Finset.range M,
      v (i + N + 1) ∈ cthickening
        (B * ((i + N + 1 : ℕ) : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) A} ≤
      ENNReal.ofReal (B ^ d) * (ENNReal.ofReal (thickeningKernelConstant d) *
        ENNReal.ofReal C * volume (cthickening (Real.sqrt d) A) *
          ENNReal.ofReal ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1))) := by
  classical
  let E (i : ℕ) : Set (Space d) := cthickening
    (B * ((i + N + 1 : ℕ) : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) A
  let K := ENNReal.ofReal (B ^ d) * ENNReal.ofReal (thickeningKernelConstant d) *
    ENNReal.ofReal C * volume (cthickening (Real.sqrt d) A)
  have hevent : {v : Path d | ∃ i ∈ Finset.range M, v (i + N + 1) ∈ E i} =
      ⋃ i ∈ Finset.range M, (fun v : Path d => v (i + N + 1)) ⁻¹' E i := by ext v; simp
  change law u {v | ∃ i ∈ Finset.range M, v (i + N + 1) ∈ E i} ≤ _
  rw [hevent]
  calc
    _ ≤ ∑ i ∈ Finset.range M, law u ((fun v : Path d => v (i + N + 1)) ⁻¹' E i) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range M, K *
        ENNReal.ofReal (((i + N + 1 : ℕ) : ℝ) ^ (-avoidanceExponent d)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiM := Finset.mem_range.mp hi
      have htime : ((i + N + 1 : ℕ) : ℝ) < T :=
        lt_of_le_of_lt (by exact_mod_cast (show i + N + 1 ≤ N + M by omega)) hT
      rw [← transitionLaw_apply _ _ _ isClosed_cthickening.measurableSet]
      exact (hH1.transition_scaled_clearance_le (by omega) (by omega) htime u A hB).trans_eq
        (by dsimp [K]; ring)
    _ = K * ENNReal.ofReal
        (∑ i ∈ Finset.range M, ((i + N + 1 : ℕ) : ℝ) ^ (-avoidanceExponent d)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), Finset.mul_sum]
    _ ≤ K * ENNReal.ofReal ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1)) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (rpow_tail_sum_le (avoidanceExponent_gt_one hd) hN M)) K
    _ = _ := by dsimp [K]; ring

end Capacity
