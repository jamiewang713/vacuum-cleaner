import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Exact exponent calculations

These results use the manuscript's values of xi and L. The clearance calculation is essential:
the late avoidance estimate in Lemma 9 cannot by itself imply exit from the L-neighborhood.
-/

namespace Capacity

theorem alpha_gt_one {d : ℝ} (hd : 3 < d) : 1 < d / 2 - 1 / (100 * d) := by
  have hpos : 0 < d := by linarith
  have hsmall : 1 / (100 * d) < 1 / 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 100 * d)).2
    nlinarith
  linarith

theorem alpha_ge_four_thirds {d : ℝ} (hd : 3 < d) :
    (4 / 3 : ℝ) ≤ d / 2 - 1 / (100 * d) := by
  have hdpos : 0 < d := by linarith
  have hsmall : 1 / (100 * d) ≤ (1 / 6 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 100 * d)).2
    nlinarith
  linarith

theorem capacity_exponent_pos {d : ℝ} (hd : 3 < d) :
    0 < 1 - 2 / (d - 2 * (1 / (100 * d))) := by
  have ha := alpha_gt_one hd
  have hden : 2 < d - 2 * (1 / (100 * d)) := by linarith
  have hfrac : 2 / (d - 2 * (1 / (100 * d))) < 1 :=
    (div_lt_one (by linarith)).2 hden
  linarith

theorem capacity_exponent_identity {d ξ : ℝ} (hd : d ≠ 0) (hξ : d - 2 * ξ ≠ 0) :
    1 - 2 / (d - 2 * ξ) = 1 - 2 / d - 4 * ξ / (d * (d - 2 * ξ)) := by
  field_simp
  ring

theorem clearance_at_r_squared {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) :
    (r ^ (2 : ℕ)) ^ (4 * (1 / (100 * d))) =
      (r ^ (1 / (2 * d))) ^ (4 / 25 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr, ← Real.rpow_mul hr]
  congr 1
  field_simp
  ring

/-- In the scale regime of the note, n^(4 xi) at n = r² is strictly smaller than L. -/
theorem clearance_lt_local_scale {d r : ℝ} (hd : 0 < d) (hr : 1 < r) :
    (r ^ (2 : ℕ)) ^ (4 * (1 / (100 * d))) < r ^ (1 / (2 * d)) := by
  rw [clearance_at_r_squared hd (by linarith)]
  have hL : 1 < r ^ (1 / (2 * d)) := by
    exact Real.one_lt_rpow hr (by positivity)
  exact Real.rpow_lt_self_of_one_lt hL (by norm_num)

end Capacity
