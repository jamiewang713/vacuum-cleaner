import Capacity.PrefixConcatenation
import Mathlib.Analysis.SpecificLimits.Basic

/-! The dyadic step from a constant-horizon coupling bound to the time profile
in once.pdf, Corollary 3.8. Every estimate concerns one fixed coupling measure.
The last dyadic horizon is truncated, and inactive scales contribute no mass. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace Capacity

def prefixDyadicHorizon (n H j : ℕ) : ℕ := min (2 ^ (j + 1) * n) H

theorem exists_prefix_dyadic_scale {n k : ℕ} (hn : 0 < n) (hnk : n < k) :
    ∃ j : ℕ, 2 ^ j * n < k ∧ k ≤ 2 ^ (j + 1) * n := by
  have hex : ∃ j : ℕ, k ≤ 2 ^ (j + 1) * n := by
    refine ⟨k, ?_⟩
    exact (Nat.le_succ k).trans ((show k + 1 < 2 ^ (k + 1) from Nat.lt_two_pow_self).le.trans
      (Nat.le_mul_of_pos_right _ hn))
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases heq : Nat.find hex with
  | zero => simpa only [pow_zero, one_mul] using hnk
  | succ j =>
      exact lt_of_not_ge (Nat.find_min hex (show j < Nat.find hex from by omega))

theorem prefixDyadicHorizon_lower {n H j : ℕ} (hj : 2 ^ j * n < H) :
    2 ^ j * n ≤ prefixDyadicHorizon n H j := by
  apply le_min _ hj.le
  rw [pow_succ]
  calc
    2 ^ j * n ≤ 2 * (2 ^ j * n) := by omega
    _ = 2 ^ j * 2 * n := by ring

theorem prefix_dyadic_error_le {n k u : ℕ} (hn : 4 ≤ n) (hu : u ≤ 2 * k)
    {ξ : ℝ} (hξ : 0 ≤ ξ) : (u : ℝ) ^ (2 * ξ) ≤ ((n : ℝ) + k) ^ (3 * ξ) := by
  have hx : (4 : ℝ) ≤ (n : ℝ) + k := by exact_mod_cast (show 4 ≤ n + k by omega)
  have hx0 : 0 ≤ (n : ℝ) + k := by positivity
  have hu' : (u : ℝ) ≤ 2 * ((n : ℝ) + k) := by
    have h : (u : ℝ) ≤ 2 * k := by exact_mod_cast hu
    nlinarith
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg u) hu' 2
  have hcube : (u : ℝ) ^ 2 ≤ ((n : ℝ) + k) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg ((n : ℝ) + k))]
  calc
    _ = ((u : ℝ) ^ 2) ^ ξ := by rw [Real.rpow_mul (Nat.cast_nonneg u)]; norm_num
    _ ≤ (((n : ℝ) + k) ^ 3) ^ ξ := Real.rpow_le_rpow (sq_nonneg _) hcube hξ
    _ = _ := by rw [Real.rpow_mul hx0]; norm_num

def prefixDyadicBad {d : ℕ} (n H : ℕ) (ξ : ℝ) (j : ℕ) : Set (Path d × Path d) :=
  if 2 ^ j * n < H then
    prefixDiscrepancy n (prefixDyadicHorizon n H j)
      (fun _ => (prefixDyadicHorizon n H j : ℝ) ^ (2 * ξ))
  else ∅

theorem prefixDiscrepancy_subset_dyadic {d : ℕ} {n H : ℕ} (hn : 4 ≤ n)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    prefixDiscrepancy (d := d) n H (fun k => ((n : ℝ) + k) ^ (3 * ξ)) ⊆
      ⋃ j : ℕ, prefixDyadicBad n H ξ j := by
  rintro p ⟨k, hkH, hk⟩
  have hnk : n < k := by
    by_contra h
    rw [prefixJoin_eq_prefix n p (le_of_not_gt h), dist_self] at hk
    exact (not_lt_of_ge (Real.rpow_nonneg (by positivity) _)) hk
  obtain ⟨j, hjlow, hjhigh⟩ := exists_prefix_dyadic_scale (by omega : 0 < n) hnk
  have hj : 2 ^ j * n < H := hjlow.trans_le hkH
  have hkU : k ≤ prefixDyadicHorizon n H j := le_min hjhigh hkH
  have hU : prefixDyadicHorizon n H j ≤ 2 * k := by
    apply (min_le_left _ _).trans
    rw [pow_succ]
    nlinarith
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  rw [prefixDyadicBad, if_pos hj]
  exact ⟨k, hkU, (prefix_dyadic_error_le hn hU hξ).trans_lt hk⟩

theorem prefix_dyadic_log_tail {n H j : ℕ} (hn : 1 ≤ n) (hj : 2 ^ j * n < H)
    {c : ℝ} (hc : 0 < c) :
    Real.exp (-c * Real.log (prefixDyadicHorizon n H j : ℝ) ^ 2) ≤
      Real.exp (-c * Real.log (n : ℝ) ^ 2) *
        (Real.exp (-c * Real.log 2 ^ 2)) ^ j := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : (2 : ℝ) ^ j * n ≤ prefixDyadicHorizon n H j := by
    exact_mod_cast prefixDyadicHorizon_lower hj
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ j * n) hlow
  rw [Real.log_mul (by positivity) hn0.ne', Real.log_pow] at hlog
  have hbase : 0 ≤ (j : ℝ) * Real.log 2 + Real.log n := by positivity
  have hsq := pow_le_pow_left₀ hbase hlog 2
  have hjj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    exact_mod_cast (show j ≤ j ^ 2 by nlinarith)
  have hcross : 0 ≤ (j : ℝ) * Real.log 2 * Real.log n := by positivity
  have hs : Real.log (n : ℝ) ^ 2 + j * Real.log 2 ^ 2 ≤
      Real.log (prefixDyadicHorizon n H j : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hjj (sq_nonneg (Real.log 2))]
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hs hc.le]

theorem prefix_dyadic_series {n : ℕ} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    (∑' j : ℕ, ENNReal.ofReal (C * Real.exp (-c * Real.log (n : ℝ) ^ 2)) *
      ENNReal.ofReal (Real.exp (-c * Real.log 2 ^ 2)) ^ j) =
      ENNReal.ofReal ((C / (1 - Real.exp (-c * Real.log 2 ^ 2))) *
        Real.exp (-c * Real.log (n : ℝ) ^ 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : Real.exp (-c * Real.log 2 ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by
    have hpos := mul_pos hc (sq_pos_of_pos hl2)
    nlinarith)
  have hden : 0 < 1 - Real.exp (-c * Real.log 2 ^ 2) := by linarith
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hd : (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-c * Real.log 2 ^ 2)) =
      ENNReal.ofReal (1 - Real.exp (-c * Real.log 2 ^ 2)) := by
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  rw [hd, ← ENNReal.ofReal_inv_of_pos hden, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem prefix_dyadic_union_le {d : ℕ} (γ : Measure (Path d × Path d))
    {n H : ℕ} (hn : 1 ≤ n) {ξ C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ u : ℕ, n ≤ u → u ≤ H →
      γ (prefixDiscrepancy n u (fun _ => (u : ℝ) ^ (2 * ξ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.log (u : ℝ) ^ 2))) :
    γ (⋃ j : ℕ, prefixDyadicBad n H ξ j) ≤
      ENNReal.ofReal ((C / (1 - Real.exp (-c * Real.log 2 ^ 2))) *
        Real.exp (-c * Real.log (n : ℝ) ^ 2)) := by
  have hterm (j : ℕ) : γ (prefixDyadicBad n H ξ j) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.log (n : ℝ) ^ 2)) *
        ENNReal.ofReal (Real.exp (-c * Real.log 2 ^ 2)) ^ j := by
    by_cases hj : 2 ^ j * n < H
    · rw [prefixDyadicBad, if_pos hj]
      have hlow : n ≤ prefixDyadicHorizon n H j := by
        have hpow : 1 ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        exact (show n ≤ 2 ^ j * n by nlinarith).trans (prefixDyadicHorizon_lower hj)
      apply (hbound _ hlow (min_le_right _ _)).trans
      have h := mul_le_mul_of_nonneg_left (prefix_dyadic_log_tail (by omega : 1 ≤ n) hj hc) hC
      have h' := ENNReal.ofReal_le_ofReal h
      rw [← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ C * Real.exp (-c * Real.log (n : ℝ) ^ 2)),
        ENNReal.ofReal_pow (Real.exp_pos _).le] at h'
      exact h'
    · simp only [prefixDyadicBad, if_neg hj, measure_empty]
      exact zero_le
  calc
    _ ≤ ∑' j : ℕ, γ (prefixDyadicBad n H ξ j) := measure_iUnion_le _
    _ ≤ _ := (ENNReal.tsum_le_tsum hterm).trans_eq (prefix_dyadic_series hC hc)

theorem prefixDiscrepancy_time_profile_le {d : ℕ} (γ : Measure (Path d × Path d))
    {n H : ℕ} (hn : 4 ≤ n) {ξ C c : ℝ} (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ u : ℕ, n ≤ u → u ≤ H →
      γ (prefixDiscrepancy n u (fun _ => (u : ℝ) ^ (2 * ξ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.log (u : ℝ) ^ 2))) :
    γ (prefixDiscrepancy n H (fun k => ((n : ℝ) + k) ^ (3 * ξ))) ≤
      ENNReal.ofReal ((C / (1 - Real.exp (-c * Real.log 2 ^ 2))) *
        Real.exp (-c * Real.log (n : ℝ) ^ 2)) :=
  (measure_mono (prefixDiscrepancy_subset_dyadic hn hξ)).trans
    (prefix_dyadic_union_le γ (by omega) hC hc hbound)

/-- Increasing the allowed error decreases the discrepancy event. -/
theorem prefixDiscrepancy_mono_error {d n H : ℕ} {a b : ℕ → ℝ}
    (hab : ∀ k ≤ H, a k ≤ b k) :
    prefixDiscrepancy (d := d) n H b ⊆ prefixDiscrepancy n H a := by
  rintro p ⟨k, hk, he⟩
  exact ⟨k, hk, (hab k hk).trans_lt he⟩

/-- The extra term absorbs the three positive split times below four. -/
def prefixTimeProfileConstant (C c : ℝ) : ℝ :=
  C / (1 - Real.exp (-c * Real.log 2 ^ 2)) + Real.exp (c * Real.log 4 ^ 2)

theorem measure_le_prefixTimeProfileConstant {d : ℕ}
    (γ : Measure (Path d × Path d)) [IsProbabilityMeasure γ]
    {A : Set (Path d × Path d)} {n : ℕ} (hn : 1 ≤ n) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hlarge : 4 ≤ n → γ A ≤ ENNReal.ofReal ((C / (1 - Real.exp (-c * Real.log 2 ^ 2))) *
      Real.exp (-c * Real.log (n : ℝ) ^ 2))) :
    γ A ≤
      ENNReal.ofReal (prefixTimeProfileConstant C c *
        Real.exp (-c * Real.log (n : ℝ) ^ 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 1 - Real.exp (-c * Real.log 2 ^ 2) := by
    have hpos := mul_pos hc (sq_pos_of_pos hl2)
    have hex : Real.exp (-c * Real.log 2 ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  by_cases hn4 : 4 ≤ n
  · apply (hlarge hn4).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn4' : (n : ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
    have hlog := Real.log_le_log hn0 hn4'
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hn1) hlog 2
    have hex : 1 ≤ Real.exp (c * Real.log 4 ^ 2) * Real.exp (-c * Real.log (n : ℝ) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
    have hconst : Real.exp (c * Real.log 4 ^ 2) ≤ prefixTimeProfileConstant C c :=
      le_add_of_nonneg_left (div_nonneg hC hden.le)
    apply (prob_le_one : γ _ ≤ 1).trans
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hex.trans
      (mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le))

theorem prefixDiscrepancy_time_profile_le_of_pos {d : ℕ}
    (γ : Measure (Path d × Path d)) [IsProbabilityMeasure γ]
    {n H : ℕ} (hn : 1 ≤ n) {ξ C c : ℝ} (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ u : ℕ, n ≤ u → u ≤ H →
      γ (prefixDiscrepancy n u (fun _ => (u : ℝ) ^ (2 * ξ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.log (u : ℝ) ^ 2))) :
    γ (prefixDiscrepancy n H (fun k => ((n : ℝ) + k) ^ (3 * ξ))) ≤
      ENNReal.ofReal (prefixTimeProfileConstant C c *
        Real.exp (-c * Real.log (n : ℝ) ^ 2)) :=
  measure_le_prefixTimeProfileConstant γ hn hC hc
    (fun hn4 => prefixDiscrepancy_time_profile_le γ hn4 hξ hC hc hbound)

/-- Strict domination lets the paper's inclusive discrepancy threshold be
controlled by the existing strict constant-horizon bad events. -/
theorem prefix_dyadic_error_lt {n k u : ℕ} (hn : 4 ≤ n) (hnk : n < k) (hu : u ≤ 2 * k)
    {ξ : ℝ} (hξ : 0 < ξ) : (u : ℝ) ^ (2 * ξ) < ((n : ℝ) + k) ^ (3 * ξ) := by
  have hx : (4 : ℝ) < (n : ℝ) + k := by exact_mod_cast (show 4 < n + k by omega)
  have hx0 : 0 ≤ (n : ℝ) + k := by positivity
  have hu' : (u : ℝ) ≤ 2 * ((n : ℝ) + k) := by
    have h : (u : ℝ) ≤ 2 * k := by exact_mod_cast hu
    nlinarith
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg u) hu' 2
  have hcube : (u : ℝ) ^ 2 < ((n : ℝ) + k) ^ 3 := by
    have hpos := mul_pos (sub_pos.mpr hx) (sq_pos_of_pos (show 0 < (n : ℝ) + k by linarith))
    nlinarith
  calc
    _ = ((u : ℝ) ^ 2) ^ ξ := by rw [Real.rpow_mul (Nat.cast_nonneg u)]; norm_num
    _ < (((n : ℝ) + k) ^ 3) ^ ξ := Real.rpow_lt_rpow (sq_nonneg _) hcube hξ
    _ = _ := by rw [Real.rpow_mul hx0]; norm_num

theorem prefix_time_profile_ge_subset_dyadic {d : ℕ} {n H : ℕ} (hn : 4 ≤ n)
    {ξ : ℝ} (hξ : 0 < ξ) :
    {p : Path d × Path d | ∃ k ≤ H,
      ((n : ℝ) + k) ^ (3 * ξ) ≤ dist (p.1 k) (prefixJoin n p k)} ⊆
      ⋃ j : ℕ, prefixDyadicBad n H ξ j := by
  rintro p ⟨k, hkH, hk⟩
  have hnk : n < k := by
    by_contra h
    rw [prefixJoin_eq_prefix n p (le_of_not_gt h), dist_self] at hk
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (not_le_of_gt (Real.rpow_pos_of_pos (by positivity) _)) hk
  obtain ⟨j, hjlow, hjhigh⟩ := exists_prefix_dyadic_scale (by omega : 0 < n) hnk
  have hj : 2 ^ j * n < H := hjlow.trans_le hkH
  have hkU : k ≤ prefixDyadicHorizon n H j := le_min hjhigh hkH
  have hU : prefixDyadicHorizon n H j ≤ 2 * k := by
    apply (min_le_left _ _).trans
    rw [pow_succ]
    nlinarith
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  rw [prefixDyadicBad, if_pos hj]
  exact ⟨k, hkU, (prefix_dyadic_error_lt hn hnk hU hξ).trans_le hk⟩

/-- Corollary 3.8 with the paper's non-strict threshold, for every positive
split time. Positive ξ is needed for the strict dyadic domination. -/
theorem prefix_time_profile_ge_le {d : ℕ}
    (γ : Measure (Path d × Path d)) [IsProbabilityMeasure γ]
    {n H : ℕ} (hn : 1 ≤ n) {ξ C c : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ u : ℕ, n ≤ u → u ≤ H →
      γ (prefixDiscrepancy n u (fun _ => (u : ℝ) ^ (2 * ξ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.log (u : ℝ) ^ 2))) :
    γ {p : Path d × Path d | ∃ k ≤ H,
      ((n : ℝ) + k) ^ (3 * ξ) ≤ dist (p.1 k) (prefixJoin n p k)} ≤
      ENNReal.ofReal (prefixTimeProfileConstant C c * Real.exp (-c * Real.log (n : ℝ) ^ 2)) := by
  apply measure_le_prefixTimeProfileConstant γ hn hC hc
  intro hn4
  exact (measure_mono (prefix_time_profile_ge_subset_dyadic hn4 hξ)).trans
    (prefix_dyadic_union_le γ hn hC hc hbound)

/-- All horizons must be bounded under this same prefix-preserving law. -/
theorem PrefixConcatenationLaw.has_time_profile {d : ℕ}
    {law : Parameters.FreshLaw d} {start : Space d} {n m : ℕ}
    {γ : Measure (Path d × Path d)} (hγ : PrefixConcatenationLaw law start n γ)
    (hn : 1 ≤ n) {ξ C c : ℝ} (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ u : ℕ, n ≤ u → u ≤ n + m →
      γ (prefixDiscrepancy n u (fun _ => (u : ℝ) ^ (2 * ξ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.log (u : ℝ) ^ 2))) :
    HasPrefixConcatenationAt law start n m
      (fun k => ((n : ℝ) + k) ^ (3 * ξ))
      (ENNReal.ofReal (prefixTimeProfileConstant C c * Real.exp (-c * Real.log (n : ℝ) ^ 2))) := by
  let := hγ.probability
  exact ⟨γ, hγ, prefixDiscrepancy_time_profile_le_of_pos γ hn hξ hC hc hbound⟩

/-- A horizon-independent family of coupling witnesses supplies the existing
quantitative interface used by the subsequent capacity arguments. -/
theorem prefixConcatenationEstimate_of_fixed_couplings {d : ℕ}
    {law : Parameters.FreshLaw d} {H : ℕ} {ξ C c : ℝ}
    (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hc : 0 < c)
    (γ : Space d → ℕ → Measure (Path d × Path d))
    (hlaw : ∀ start n, PrefixConcatenationLaw law start n (γ start n))
    (hbound : ∀ start n u, 1 ≤ n → n ≤ u → u ≤ H →
      γ start n (prefixDiscrepancy n u (fun _ => (u : ℝ) ^ (2 * ξ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.log (u : ℝ) ^ 2))) :
    PrefixConcatenationEstimate law H ξ (prefixTimeProfileConstant C c) c := by
  intro start n m hn hnm
  exact (hlaw start n).has_time_profile hn hξ hC hc
    (fun u hnu hu => hbound start n u hn hnu (hu.trans hnm))

end Capacity
