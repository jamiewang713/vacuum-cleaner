import Capacity.Basic
import Mathlib.Tactic

/-! The original scale restrictions imply a uniform bound on the cell covering cost.
The deliberately coarse absolute constant avoids imposing the false extra condition delta >= 1. -/

noncomputable section

namespace Capacity.Parameters

theorem exp_half_dim_le_L {d : ℕ} (p : Parameters d) (h : p.AdmissibleScales) :
    Real.exp ((d : ℝ) / 2) ≤ p.L := by
  have hdNat := h.1
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) := by positivity
  have hpow := Real.rpow_le_rpow (Real.exp_pos _).le h.2.2.1 he
  rw [← Real.exp_mul] at hpow
  have hid : (d : ℝ) ^ 2 * (1 / (2 * (d : ℝ))) = (d : ℝ) / 2 := by
    field_simp
  simpa only [hid, L] using hpow

theorem dim_div_le_delta {d : ℕ} (p : Parameters d) (h : p.AdmissibleScales) :
    (d : ℝ) / 4800 ≤ p.delta := by
  have hdNat := h.1
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hcubic := Real.pow_div_factorial_le_exp ((d : ℝ) / 2)
    (show 0 ≤ (d : ℝ) / 2 by positivity) 3
  norm_num at hcubic
  have hL := p.exp_half_dim_le_L h
  have hpower : (d : ℝ) ^ (3 / 2 : ℝ) ≤ (d : ℝ) ^ 2 := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hd1 (show (3 / 2 : ℝ) ≤ (2 : ℕ) by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hpower hd.le
  have hden : 0 < 100 * (d : ℝ) ^ (3 / 2 : ℝ) := by positivity
  apply (le_div_iff₀ hden).2
  nlinarith

theorem cell_cover_count_le {d : ℕ} (p : Parameters d) (h : p.AdmissibleScales) :
    (((⌊p.delta⌋₊ + 1) ^ d : ℕ) : ℝ) ≤ Real.exp 4800 * p.delta ^ d := by
  have hδ := p.delta_pos_of_admissible h
  have hfloor : (⌊p.delta⌋₊ : ℝ) ≤ p.delta := Nat.floor_le hδ.le
  have hratio : (d : ℝ) / p.delta ≤ 4800 := by
    apply (div_le_iff₀ hδ).2
    have := p.dim_div_le_delta h
    linarith
  have hbase : p.delta + 1 ≤ p.delta * Real.exp (1 / p.delta) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / p.delta)) hδ.le
    have hid : p.delta * (1 / p.delta + 1) = p.delta + 1 := by field_simp; ring
    rwa [hid] at he
  calc
    _ = ((⌊p.delta⌋₊ : ℝ) + 1) ^ d := by norm_cast
    _ ≤ (p.delta + 1) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    _ ≤ (p.delta * Real.exp (1 / p.delta)) ^ d :=
      pow_le_pow_left₀ (by positivity) hbase d
    _ = p.delta ^ d * Real.exp ((d : ℝ) / p.delta) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    _ ≤ p.delta ^ d * Real.exp 4800 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hratio) (by positivity)
    _ = _ := mul_comm _ _

end Capacity.Parameters
