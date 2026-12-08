import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
import Capacity.Scales

/-! The numerical heat-kernel series estimate used in Lemma 11. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Capacity

theorem rpow_tail_sum_le {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 0 < N) (M : ℕ) :
    ∑ n ∈ Finset.range M, ((n + N + 1 : ℕ) : ℝ) ^ (-α) ≤
      (N : ℝ) ^ (1 - α) / (α - 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-α)) (Set.Icc (N : ℝ) ((N + M : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hNr.trans_le hx.1) hxy (by linarith)
  have hint := integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) hNr
  have hbound := hanti.sum_Ico_le_integral hint
    (fun x hx => Real.rpow_nonneg (hNr.trans (mem_Ioi.mp hx)).le _)
  have hsum : (∑ n ∈ Finset.Ico N (N + M), ((n + 1 : ℕ) : ℝ) ^ (-α)) =
      ∑ n ∈ Finset.range M, ((n + N + 1 : ℕ) : ℝ) ^ (-α) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  rw [hsum, integral_Ioi_rpow_of_lt (by linarith : -α < -1) hNr] at hbound
  calc
    _ ≤ -(N : ℝ) ^ (-α + 1) / (-α + 1) := hbound
    _ = _ := by
      rw [show -α + 1 = 1 - α by ring]
      field_simp [show α - 1 ≠ 0 by linarith, show 1 - α ≠ 0 by linarith]
      ring

theorem min_kernel_sum_le_cutoff {U α : ℝ} (hU : 0 ≤ U) (hα : 1 < α)
    {N : ℕ} (hN : 0 < N) (H : ℕ) :
    ∑ n ∈ Finset.range H, min 1 (U * ((n + 1 : ℕ) : ℝ) ^ (-α)) ≤
      N + U * ((N : ℝ) ^ (1 - α) / (α - 1)) := by
  have hfirst (K : ℕ) :
      (∑ n ∈ Finset.range K, min 1 (U * ((n + 1 : ℕ) : ℝ) ^ (-α))) ≤ K := by
    calc
      _ ≤ ∑ _n ∈ Finset.range K, (1 : ℝ) :=
        Finset.sum_le_sum (fun _ _ => min_le_left _ _)
      _ = _ := by simp
  by_cases hNH : N ≤ H
  · have hdecomp : H = N + (H - N) := by omega
    rw [hdecomp, Finset.sum_range_add]
    have htail :
        (∑ n ∈ Finset.range (H - N), min 1 (U * ((N + n + 1 : ℕ) : ℝ) ^ (-α))) ≤
          U * ((N : ℝ) ^ (1 - α) / (α - 1)) := by
      calc
        _ ≤ ∑ n ∈ Finset.range (H - N), U * ((N + n + 1 : ℕ) : ℝ) ^ (-α) :=
          Finset.sum_le_sum (fun _ _ => min_le_right _ _)
        _ = U * ∑ n ∈ Finset.range (H - N), ((n + N + 1 : ℕ) : ℝ) ^ (-α) := by
          rw [Finset.mul_sum]
          simp [Nat.add_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_tail_sum_le hα hN _) hU
    exact add_le_add (hfirst N) htail
  · have hHN : (H : ℝ) ≤ N := by exact_mod_cast (by omega : H ≤ N)
    have htail : 0 ≤ U * ((N : ℝ) ^ (1 - α) / (α - 1)) := by positivity
    exact (hfirst H).trans (by linarith)

theorem rpow_sum_le {α : ℝ} (hα : 1 < α) (H : ℕ) :
    ∑ n ∈ Finset.range H, ((n + 1 : ℕ) : ℝ) ^ (-α) ≤ 1 + 1 / (α - 1) := by
  cases H with
  | zero => simp; positivity
  | succ M =>
    rw [Finset.sum_range_succ']
    have ht := rpow_tail_sum_le hα (N := 1) (by omega) M
    simp only [Nat.cast_one, Real.one_rpow] at ht
    simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right ht 1

/-- Lemma 11's power of U, with an explicit constant depending only on α. -/
theorem min_kernel_sum_le {U α : ℝ} (hU : 0 < U) (hα : 1 < α) (H : ℕ) :
    ∑ n ∈ Finset.range H, min 1 (U * ((n + 1 : ℕ) : ℝ) ^ (-α)) ≤
      (2 + 1 / (α - 1)) * U ^ (1 / α) := by
  have hαpos : 0 < α := by linarith
  have hden : 0 < α - 1 := by linarith
  by_cases hUone : U ≤ 1
  · have hpower : U ≤ U ^ (1 / α) :=
      Real.self_le_rpow_of_le_one hU.le hUone ((div_le_one hαpos).2 hα.le)
    calc
      _ ≤ U * ∑ n ∈ Finset.range H, ((n + 1 : ℕ) : ℝ) ^ (-α) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ ≤ U * (1 + 1 / (α - 1)) :=
        mul_le_mul_of_nonneg_left (rpow_sum_le hα H) hU.le
      _ ≤ U ^ (1 / α) * (1 + 1 / (α - 1)) :=
        mul_le_mul_of_nonneg_right hpower (by positivity)
      _ ≤ _ := by
        have : 0 < U ^ (1 / α) := Real.rpow_pos_of_pos hU _
        nlinarith
  · let b : ℝ := U ^ (1 / α)
    have hb : 0 < b := Real.rpow_pos_of_pos hU _
    have hb1 : 1 ≤ b := Real.one_le_rpow (by linarith) (by positivity)
    let N : ℕ := ⌈b⌉₊
    have hbN : b ≤ (N : ℝ) := Nat.le_ceil b
    have hN : 0 < N := Nat.ceil_pos.mpr hb
    have hNle : (N : ℝ) ≤ 2 * b := by
      have := Nat.ceil_lt_add_one hb.le
      dsimp [N]
      linarith
    have hpow : (N : ℝ) ^ (1 - α) ≤ b ^ (1 - α) :=
      Real.rpow_le_rpow_of_nonpos hb hbN (by linarith)
    have hidentity : U * b ^ (1 - α) = b := by
      dsimp [b]
      rw [← Real.rpow_mul hU.le]
      nth_rw 1 [← Real.rpow_one U]
      rw [← Real.rpow_add hU]
      congr 1
      field_simp
      ring
    calc
      _ ≤ (N : ℝ) + U * ((N : ℝ) ^ (1 - α) / (α - 1)) :=
        min_kernel_sum_le_cutoff hU.le hα hN H
      _ ≤ 2 * b + U * (b ^ (1 - α) / (α - 1)) := by
        apply add_le_add hNle
        apply mul_le_mul_of_nonneg_left _ hU.le
        exact div_le_div_of_nonneg_right hpow hden.le
      _ = (2 + 1 / (α - 1)) * U ^ (1 / α) := by
        rw [← mul_div_assoc, hidentity]
        dsimp [b]
        ring

/-- A dimension-independent numerical constant once α ≥ 4/3. -/
theorem min_kernel_sum_le_five {U α : ℝ} (hU : 0 < U) (hα : (4 / 3 : ℝ) ≤ α)
    (H : ℕ) :
    ∑ n ∈ Finset.range H, min 1 (U * ((n + 1 : ℕ) : ℝ) ^ (-α)) ≤
      5 * U ^ (1 / α) := by
  have hden : 0 < α - 1 := by linarith
  have hrecip : 1 / (α - 1) ≤ 3 := (div_le_iff₀ hden).2 (by linarith)
  calc
    _ ≤ (2 + 1 / (α - 1)) * U ^ (1 / α) := min_kernel_sum_le hU (by linarith) H
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hU.le _)

/-- The series estimate with exactly the dimension and xi of the manuscript. -/
theorem kernel_series_capacity_exponent {d U : ℝ} (hd : 3 < d) (hU : 0 < U) (H : ℕ) :
    ∑ n ∈ Finset.range H,
      min 1 (U * ((n + 1 : ℕ) : ℝ) ^ (-(d / 2 - 1 / (100 * d)))) ≤
        5 * U ^ (2 / (d - 2 * (1 / (100 * d)))) := by
  have h := min_kernel_sum_le_five hU (alpha_ge_four_thirds hd) H
  have hid : 1 / (d / 2 - 1 / (100 * d)) = 2 / (d - 2 * (1 / (100 * d))) := by
    field_simp
  simpa only [hid] using h

end Capacity
