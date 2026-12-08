import Capacity.ScaledClearance
import Capacity.LastExit

/-! Clearance beyond the L-neighborhood, derived from H1 and thickened non-heaviness.

The forbidden radius is L + 2 n^(4 xi), not merely n^(4 xi). The extra factor L^d is
exactly r^(1/2). Consequently the corrected error tends to zero for each fixed d >= 6.
All estimates retain the original finite time horizon.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace Capacity

def bufferedAvoidanceExponent (d : ℕ) : ℝ := avoidanceScaleExponent d + 1 / 2

def bufferedAvoidanceConstant (d : ℕ) : ℝ := (3 : ℝ) ^ d * avoidanceScaleConstant d

theorem bufferedAvoidanceExponent_neg {d : ℕ} (hd : 6 ≤ d) :
    bufferedAvoidanceExponent d < 0 := by
  have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hsmall : 2 / (100 * (d : ℝ)) ≤ (1 / 300 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 100 * (d : ℝ))).2
    linarith
  unfold bufferedAvoidanceExponent avoidanceScaleExponent
  linarith

theorem buffered_avoidance_error_tendsto_zero {d : ℕ} (hd : 6 ≤ d) (C : ℝ) :
    Tendsto (fun r : ℝ => C * bufferedAvoidanceConstant d * r ^ bufferedAvoidanceExponent d)
      atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (neg_pos.mpr (bufferedAvoidanceExponent_neg hd))
  simpa only [neg_neg, mul_zero] using h.const_mul (C * bufferedAvoidanceConstant d)

namespace Parameters

def bufferedClearanceFailure {d : ℕ} (p : Parameters d) (A : Set (Space d)) : Set (Path d) :=
  {v | ∃ n : ℕ, ⌊p.r ^ 2 / 2⌋₊ ≤ n ∧ (n : ℝ) < p.T ∧
    v n ∈ cthickening (p.L + 2 * (n : ℝ) ^ (4 * p.xi)) A}

theorem bufferedClearanceFailure_measurable {d : ℕ} (p : Parameters d) (A : Set (Space d)) :
    MeasurableSet (p.bufferedClearanceFailure A) := by
  classical
  have heq : p.bufferedClearanceFailure A = ⋃ n : ℕ,
      if ⌊p.r ^ 2 / 2⌋₊ ≤ n ∧ (n : ℝ) < p.T then
        (fun v : Path d => v n) ⁻¹' cthickening (p.L + 2 * (n : ℝ) ^ (4 * p.xi)) A else ∅ := by
    ext v
    simp only [bufferedClearanceFailure, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨n, hlo, hhi, hmem⟩
      refine ⟨n, ?_⟩
      rw [if_pos (show ⌊p.r ^ 2 / 2⌋₊ ≤ n ∧ (n : ℝ) < p.T from ⟨hlo, hhi⟩)]
      exact hmem
    · rintro ⟨n, hn⟩
      split_ifs at hn with htime
      · exact ⟨n, htime.1, htime.2, hn⟩
      · exact False.elim hn
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  split_ifs
  · exact isClosed_cthickening.measurableSet.preimage (measurable_pi_apply n)
  · exact MeasurableSet.empty

theorem L_pow_dimension {d : ℕ} (p : Parameters d) (hd : 0 < d) (hr : 0 ≤ p.r) :
    p.L ^ d = p.r ^ (1 / 2 : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.rpow_natCast]
  unfold L
  rw [← Real.rpow_mul hr]
  congr 1
  field_simp

theorem exists_late_window_indices {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    ∃ N M : ℕ, 0 < N ∧ p.r ^ 2 / 4 ≤ (N : ℝ) ∧ ((N + M : ℕ) : ℝ) < p.T ∧
      ∀ n : ℕ, ⌊p.r ^ 2 / 2⌋₊ ≤ n → (n : ℝ) < p.T →
        ∃ i ∈ Finset.range M, i + N + 1 = n := by
  let N : ℕ := ⌈p.r ^ 2 / 4⌉₊
  let H : ℕ := ⌈p.T⌉₊ - 1
  let M : ℕ := H - N
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hr3 : 3 ≤ p.r := by
    have h := Real.add_one_le_exp ((d : ℝ) ^ 2)
    nlinarith [hp.2.2.1]
  have hrpos : 0 < p.r := by linarith
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hNr : p.r ^ 2 / 4 ≤ (N : ℝ) := Nat.le_ceil _
  have hNlate : (N : ℝ) < p.r ^ 2 / 2 - 1 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ p.r ^ 2 / 4 by positivity)
    change (⌈p.r ^ 2 / 4⌉₊ : ℝ) < _
    nlinarith
  have hNceil : N < ⌈p.T⌉₊ := Nat.lt_ceil.mpr
    ((by linarith : (N : ℝ) < p.r ^ 2 / 2).trans (p.r_sq_half_lt_T hp))
  have hNH : N ≤ H := by dsimp [H]; omega
  have hNM : N + M = H := Nat.add_sub_of_le hNH
  have hceilpos : 1 ≤ ⌈p.T⌉₊ := by omega
  have hHT : (H : ℝ) < p.T := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ p.T from (Real.exp_pos _).trans hp.2.1 |>.le)
    dsimp [H]
    rw [Nat.cast_sub hceilpos, Nat.cast_one]
    linarith
  refine ⟨N, M, hN, hNr, by simpa only [hNM] using hHT, ?_⟩
  intro n hnlate hnT
  have hfloor := Nat.lt_floor_add_one (p.r ^ 2 / 2)
  have hnreal : (⌊p.r ^ 2 / 2⌋₊ : ℝ) ≤ n := by exact_mod_cast hnlate
  have hNn : N < n := by exact_mod_cast (show (N : ℝ) < n by linarith)
  have hnceil : n < ⌈p.T⌉₊ := Nat.lt_ceil.mpr hnT
  have hnH : n ≤ H := by dsimp [H]; omega
  refine ⟨n - N - 1, Finset.mem_range.mpr ?_, by omega⟩
  dsimp [M]
  omega

theorem buffered_clearance_radius_le_scaled {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {n : ℕ} (hn : 1 ≤ n) :
    p.L + 2 * (n : ℝ) ^ (4 * p.xi) ≤ 3 * p.L * (n : ℝ) ^ (4 * p.xi) := by
  have hL := (p.admissible_scale_bounds hp).2.1
  have hs : 1 ≤ (n : ℝ) ^ (4 * p.xi) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by unfold xi; positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hs)]

theorem buffered_nonheavy_avoidance_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] {A : Set (Space d)}
    (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) :
    law u (p.bufferedClearanceFailure A) ≤ ENNReal.ofReal C * ENNReal.ofReal
      (bufferedAvoidanceConstant d * p.r ^ bufferedAvoidanceExponent d) := by
  obtain ⟨N, M, hN, hNr, hT, hindices⟩ := p.exists_late_window_indices hp
  have hr : 0 < p.r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (p.admissible_scale_bounds hp).1
  have hL := (p.admissible_scale_bounds hp).2.1
  have hB : 1 ≤ 3 * p.L := by linarith
  have hsub : p.bufferedClearanceFailure A ⊆ {v | ∃ i ∈ Finset.range M,
      v (i + N + 1) ∈ cthickening
        ((3 * p.L) * ((i + N + 1 : ℕ) : ℝ) ^ (4 * p.xi)) A} := by
    intro v hv
    obtain ⟨n, hnlo, hnhi, hnA⟩ := hv
    obtain ⟨i, hi, rfl⟩ := hindices n hnlo hnhi
    exact ⟨i, hi, cthickening_mono (p.buffered_clearance_radius_le_scaled hp (by omega)) A hnA⟩
  have hbase := hH1.late_scaled_clearance_failure_le hp.1 u A hB hN hT
  have hmass := p.thickened_volume_le_of_local_nonheavy hp hA hn
  have hD : 0 ≤ thickeningKernelConstant d := by unfold thickeningKernelConstant; positivity
  have hmass0 : 0 ≤ (8 * p.r) ^ ((d : ℝ) / 2) := by positivity
  have hscale := thickened_mass_times_tail_le hp.1 hr hNr
  have hid : (3 * p.L) ^ d * (avoidanceScaleConstant d * p.r ^ avoidanceScaleExponent d) =
      bufferedAvoidanceConstant d * p.r ^ bufferedAvoidanceExponent d := by
    rw [mul_pow, p.L_pow_dimension (by have := hp.1; omega) hr.le]
    unfold bufferedAvoidanceConstant bufferedAvoidanceExponent
    rw [Real.rpow_add hr]
    ring
  calc
    _ ≤ ENNReal.ofReal ((3 * p.L) ^ d) * (ENNReal.ofReal (thickeningKernelConstant d) *
        ENNReal.ofReal C * volume (cthickening (Real.sqrt d) A) *
          ENNReal.ofReal ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1))) :=
      (measure_mono hsub).trans hbase
    _ ≤ ENNReal.ofReal ((3 * p.L) ^ d) * (ENNReal.ofReal (thickeningKernelConstant d) *
        ENNReal.ofReal C * ENNReal.ofReal ((8 * p.r) ^ ((d : ℝ) / 2)) *
          ENNReal.ofReal ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1))) := by
      gcongr
    _ = ENNReal.ofReal C * (ENNReal.ofReal ((3 * p.L) ^ d) * ENNReal.ofReal
        (thickeningKernelConstant d * (8 * p.r) ^ ((d : ℝ) / 2) *
          ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1)))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hD hmass0), ENNReal.ofReal_mul hD]
      ring
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal ((3 * p.L) ^ d) * ENNReal.ofReal
        (avoidanceScaleConstant d * p.r ^ avoidanceScaleExponent d)) := by
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (show 0 ≤ (3 * p.L) ^ d by positivity), hid]

theorem buffered_nonheavy_avoidance_probability {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] {A : Set (Space d)}
    (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) :
    1 - ENNReal.ofReal C * ENNReal.ofReal
      (bufferedAvoidanceConstant d * p.r ^ bufferedAvoidanceExponent d) ≤
    law u {v | ∀ n : ℕ, ⌊p.r ^ 2 / 2⌋₊ ≤ n → (n : ℝ) < p.T →
      ENNReal.ofReal (p.L + 2 * (n : ℝ) ^ (4 * p.xi)) < infEDist (v n) A} := by
  have heq : {v : Path d | ∀ n : ℕ, ⌊p.r ^ 2 / 2⌋₊ ≤ n → (n : ℝ) < p.T →
      ENNReal.ofReal (p.L + 2 * (n : ℝ) ^ (4 * p.xi)) < infEDist (v n) A} =
      (p.bufferedClearanceFailure A)ᶜ := by
    ext v
    simp [bufferedClearanceFailure, mem_cthickening_iff]
  rw [heq, prob_compl_eq_one_sub (p.bufferedClearanceFailure_measurable A)]
  exact tsub_le_tsub_left (p.buffered_nonheavy_avoidance_bound hp hH1 u hA hn) 1

end Parameters
end Capacity
