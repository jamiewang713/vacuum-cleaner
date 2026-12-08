import Capacity.BrownianEarlyLastExit
import Capacity.BufferChoice
import Capacity.EscapeGeometry

/-! Discharge the early-last-exit comparison error on the manuscript scales.
This removes H2 from the lower-time estimate. PoissonAnnularPlacement.lean
also removes it from annular placement using the strengthened concatenation;
the macroscopic route remains open. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Parameters

universe u

theorem early_lastExit_brownian_scale_bounds {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ))) :
    1 ≤ ⌊p.L ^ (1 / 3 : ℝ)⌋₊ ∧
    ⌊p.L ^ (1 / 3 : ℝ)⌋₊ ≤ ⌊2 * p.R ^ 2⌋₊ ∧
    p.L / 2 ≤ p.L - p.a ∧
    (((⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) + ⌊p.L ^ (1 / 3 : ℝ)⌋₊) ^
      (1 / 3 + 5 * p.xi) ≤ (p.L - p.a) / 2) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hr1, hL1, _, hR4⟩ := p.admissible_scale_bounds hp
  have hL64 : 64 ≤ p.L := by
    have he := (Real.add_one_le_exp ((d : ℝ) / 2)).trans (p.exp_half_dim_le_L hp)
    linarith
  have hL0 : 0 < p.L := by linarith
  have hbuffer : p.L / 2 ≤ p.L - p.a := by
    rw [ha]
    exact (p.chosen_buffer_bounds hp).2.2
  have hK1 : 1 ≤ ⌊p.L ^ (1 / 3 : ℝ)⌋₊ :=
    Nat.floor_pos.mpr (Real.one_le_rpow hL1 (by norm_num))
  have hKle : (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ p.L ^ (1 / 3 : ℝ) :=
    Nat.floor_le (by positivity)
  have hthird : p.L ^ (1 / 3 : ℝ) ≤ Real.sqrt p.L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hsqrt4 : 4 ≤ Real.sqrt p.L := by
    have := Real.sqrt_le_sqrt (show (16 : ℝ) ≤ p.L by linarith)
    norm_num at this
    exact this
  have hsquare := Real.sq_sqrt hL0.le
  have hsqrt : Real.sqrt p.L ≤ p.L / 4 := by nlinarith
  have hR0 : 0 ≤ p.R := by unfold R; positivity
  have hrR : p.r ≤ p.R := hp.2.2.2.1.trans (div_le_self hR0 (by linarith))
  have hLR : p.L ≤ p.R := (by linarith [p.four_mul_L_le_r hp] : p.L ≤ p.r).trans hrR
  have hR2 : 2 ≤ p.R := by nlinarith
  have hKH : ⌊p.L ^ (1 / 3 : ℝ)⌋₊ ≤ ⌊2 * p.R ^ 2⌋₊ := by
    apply Nat.le_floor
    nlinarith [hKle.trans hthird]
  refine ⟨hK1, hKH, hbuffer, ?_⟩
  have hbase1 : (1 : ℝ) ≤ (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) + ⌊p.L ^ (1 / 3 : ℝ)⌋₊ := by
    have h : (1 : ℝ) ≤ (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hK1
    linarith
  have hbaseL : (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) + ⌊p.L ^ (1 / 3 : ℝ)⌋₊ ≤ p.L := by
    linarith [hKle.trans hthird]
  have hξ : 1 / 3 + 5 * p.xi ≤ (1 / 2 : ℝ) := by
    have hi : p.xi ≤ (1 / 100 : ℝ) := by
      unfold xi
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  calc
    _ ≤ ((⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) + ⌊p.L ^ (1 / 3 : ℝ)⌋₊) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 hξ
    _ ≤ p.L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hbaseL (by norm_num)
    _ = Real.sqrt p.L := (Real.sqrt_eq_rpow p.L).symm
    _ ≤ (p.L - p.a) / 2 := by linarith

theorem brownian_early_lastExit_lower_tail {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    {law : FreshLaw d} {Cb cb varianceLo varianceHi : ℝ}
    (hCb : 0 ≤ Cb) (hvHi : 0 ≤ varianceHi)
    (hBrownian : BrownianCleanerEstimate.{u} law ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (A : Set (Space d)) (start : Space d) (hstart : start ∈ A)
    {J : ℕ} (hJ : ⌊p.L ^ (1 / 3 : ℝ)⌋₊ ≤ J) :
    (law start).real {v | lastExitWithin v (p.obstacle A) J ≤ ⌊p.L ^ (1 / 3 : ℝ)⌋₊} ≤
      16 * varianceHi * d * p.L ^ (-5 / 3 : ℝ) +
        Cb * Real.exp (-cb * Real.log (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) ^ 2) := by
  obtain ⟨hK, hKH, hc, he⟩ := p.early_lastExit_brownian_scale_bounds hp hd ha
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have hc0 : 0 < p.L - p.a := by linarith
  have hraw := brownian_cleaner_early_lastExit_bound hBrownian hCb hK hKH hJ hc0 he A start hstart
  apply hraw.trans
  apply add_le_add _ le_rfl
  have hnum : 4 * varianceHi * (d : ℝ) * (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤
      4 * varianceHi * d * p.L ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
  have hden : (p.L / 2) ^ 2 ≤ (p.L - p.a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hc 2
  calc
    _ ≤ (4 * varianceHi * d * p.L ^ (1 / 3 : ℝ)) / (p.L - p.a) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ (4 * varianceHi * d * p.L ^ (1 / 3 : ℝ)) / (p.L / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 16 * varianceHi * d * (p.L ^ (1 / 3 : ℝ) / p.L ^ (2 : ℕ)) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hL]
      norm_num

end Capacity.Parameters
