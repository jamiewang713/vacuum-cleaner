import Capacity.GeometricBlockGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A covering block count with an explicit power lower bound on its
success probability. No logarithmic rounding estimates are assumed. -/

noncomputable section

open scoped NNReal

namespace Capacity

/-- Choose enough geometric blocks to cover T, retaining an explicit
power bound. The count is derived from two neighboring powers of four. -/
theorem geometric_cover_probability {a : ℝ≥0} (ha : 0 < a) (T : ℝ≥0)
    {η q : ℝ} (hη : 0 ≤ η) (hq : (4 : ℝ) ^ (-η) ≤ q) :
    ∃ k : ℕ, 0 < k ∧ T ≤ geometricBlockTime a k ∧
      (4 : ℝ) ^ (-η) * (1 + 3 * (T : ℝ) / a) ^ (-η) ≤ q ^ k := by
  let x : ℝ := 1 + 3 * (T : ℝ) / a
  have har : (0 : ℝ) < a := ha
  have hx : 1 ≤ x := by
    dsimp [x]
    exact le_add_of_nonneg_right (by positivity)
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hx (show (1 : ℝ) < 4 by norm_num)
  refine ⟨n + 1, Nat.succ_pos _, ?_, ?_⟩
  · have hmul := mul_lt_mul_of_pos_left hn' har
    have hax : (a : ℝ) * x = a + 3 * (T : ℝ) := by
      dsimp [x]
      field_simp
    rw [hax] at hmul
    have hi := geometricBlockTime_identity a (n + 1)
    change (T : ℝ) ≤ geometricBlockTime a (n + 1)
    nlinarith
  · have hfour : (4 : ℝ) ^ (n + 1) ≤ 4 * x := by
      rw [pow_succ]
      nlinarith
    have hmono := Real.rpow_le_rpow_of_nonpos
      (pow_pos (show (0 : ℝ) < 4 by norm_num) (n + 1)) hfour (neg_nonpos.mpr hη)
    have heq : ((4 : ℝ) ^ (-η)) ^ (n + 1) = ((4 : ℝ) ^ (n + 1)) ^ (-η) := by
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm,
        Real.rpow_natCast_mul (by norm_num)]
    have hp := pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) (-η)).le hq (n + 1)
    calc
      (4 : ℝ) ^ (-η) * (1 + 3 * (T : ℝ) / a) ^ (-η) = (4 * x) ^ (-η) :=
        (Real.mul_rpow (by norm_num) hxp.le).symm
      _ ≤ ((4 : ℝ) ^ (n + 1)) ^ (-η) := hmono
      _ = ((4 : ℝ) ^ (-η)) ^ (n + 1) := heq.symm
      _ ≤ q ^ (n + 1) := hp

/-- Every positive exponent can be achieved with a fixed block budget.
One explicit choice is M=2/(1-4^(-eta)); it is independent of dimension. -/
theorem geometric_probability_parameter {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ (4 : ℝ) ^ (-η) ≤ 1 - 1 / M := by
  let b := (4 : ℝ) ^ (-η)
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hη)
  have hd : 0 < 1 - b := sub_pos.mpr hb1
  let M := 2 / (1 - b)
  have hM : 1 ≤ M := (le_div_iff₀ hd).mpr (by linarith)
  have hinv : 1 / M = (1 - b) / 2 := by
    dsimp [M]
    field_simp
  refine ⟨M, hM, ?_⟩
  change b ≤ 1 - 1 / M
  rw [hinv]
  linarith

end Capacity
