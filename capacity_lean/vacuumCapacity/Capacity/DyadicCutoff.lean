import Capacity.LayerCake
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Selecting finite dyadic levels above a positive cutoff, with an explicit
remainder and depth bound. Cutoffs greater than one are handled by depth zero. -/

noncomputable section
namespace Capacity

theorem dyadic_antitone : Antitone dyadic := by
  intro i j hij
  exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hij

theorem log_dyadic (j : ℕ) : Real.log (dyadic j) = -(j : ℝ) * Real.log 2 := by
  rw [dyadic, Real.log_pow, Real.log_inv]
  ring

def dyadicCutoffDepth (q : ℝ) : ℕ := ⌊-Real.log q / Real.log 2⌋₊

theorem dyadicCutoffDepth_properties {q : ℝ} (hq : 0 < q) :
    dyadic (dyadicCutoffDepth q) ≤ 2 * q ∧
      (∀ j < dyadicCutoffDepth q, q ≤ dyadic (j + 1)) ∧
      (dyadicCutoffDepth q : ℝ) ≤ max 0 (-Real.log q / Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hq1 : q < 1
  · have ht : 0 ≤ -Real.log q / Real.log 2 := by
      have hlq := Real.log_neg hq hq1
      exact div_nonneg (neg_nonneg.mpr hlq.le) hl2.le
    have hlo : (dyadicCutoffDepth q : ℝ) ≤ -Real.log q / Real.log 2 := Nat.floor_le ht
    have hhi : -Real.log q / Real.log 2 < (dyadicCutoffDepth q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcut : q ≤ dyadic (dyadicCutoffDepth q) := by
      apply (Real.log_le_log_iff hq (dyadic_pos _)).mp
      rw [log_dyadic]
      have hh := (le_div_iff₀ hl2).mp hlo
      linarith
    have hrem : dyadic (dyadicCutoffDepth q + 1) < q := by
      apply (Real.log_lt_log_iff (dyadic_pos _) hq).mp
      rw [log_dyadic]
      have hh := (div_lt_iff₀ hl2).mp hhi
      push_cast
      nlinarith
    rw [dyadic_succ] at hrem
    refine ⟨by linarith, ?_, hlo.trans (le_max_right _ _)⟩
    intro j hj
    exact hcut.trans (dyadic_antitone (by omega))
  · have hqge : 1 ≤ q := le_of_not_gt hq1
    have hlogq : 0 ≤ Real.log q := Real.log_nonneg hqge
    have hnonpos : -Real.log q / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hl2.le
    have hzero : dyadicCutoffDepth q = 0 := Nat.floor_eq_zero.mpr (by linarith)
    rw [hzero]
    simp only [dyadic, pow_zero, Nat.not_lt_zero, false_implies, implies_true, Nat.cast_zero,
      true_and]
    exact ⟨by linarith, le_max_left _ _⟩

end Capacity
