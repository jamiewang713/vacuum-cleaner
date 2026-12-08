import Capacity.BrownianRouteGeometry

/-! Concrete deterministic times and geometric margins for the Brownian route.
These are numerical consequences, not additional probabilistic premises. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

theorem brownian_route_access_time {Q R : ℝ} (hQ : 1 ≤ Q) (hR : 16 * Q ≤ R) :
    let N : ℕ := ⌊(R / (8 * Q)) ^ 2⌋₊
    0 < N ∧ R / (12 * Q) ≤ Real.sqrt (N : ℝ) ∧
      Real.sqrt (N : ℝ) ≤ R / (8 * Q) ∧ (N : ℝ) ≤ R ^ 2 / 64 := by
  let N : ℕ := ⌊(R / (8 * Q)) ^ 2⌋₊
  have hQ0 : 0 < Q := by linarith
  have hR0 : 0 < R := by linarith
  have hx : 2 ≤ R / (8 * Q) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num only [Nat.cast_one]; nlinarith)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNle : (N : ℝ) ≤ (R / (8 * Q)) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hNlo : (R / (8 * Q)) ^ 2 / 2 ≤ (N : ℝ) := by
    have hf := Nat.lt_floor_add_one ((R / (8 * Q)) ^ 2)
    change (R / (8 * Q)) ^ 2 < (N : ℝ) + 1 at hf
    linarith
  have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have he : R / (12 * Q) = (2 / 3 : ℝ) * (R / (8 * Q)) := by ring
    rw [he]
    apply (sq_le_sq₀ (by positivity : 0 ≤ (2 / 3 : ℝ) * (R / (8 * Q))) (Real.sqrt_nonneg _)).mp
    nlinarith
  · exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp (by nlinarith)
  · have hxR : R / (8 * Q) ≤ R / 8 :=
      div_le_div_of_nonneg_left hR0.le (by norm_num) (by linarith)
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ R / (8 * Q)) hxR 2
    nlinarith

theorem brownian_route_initial_time {r : ℝ} (hr : 1 ≤ r) :
    r ^ 2 ≤ (⌈20 * r ^ 2⌉₊ : ℝ) ∧ (⌈20 * r ^ 2⌉₊ : ℝ) ≤ 25 * r ^ 2 := by
  have hlo := Nat.le_ceil (20 * r ^ 2)
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 20 * r ^ 2 by positivity)
  constructor <;> nlinarith

theorem brownian_route_box_scales {d : ℕ} (hd : 3000000 ≤ d) {r R : ℝ}
    (hr : 0 < r) (hrR : r * (d : ℝ) ≤ R) :
    let w := R / (128 * Real.sqrt (d : ℝ))
    0 < w ∧ 13 * r ≤ w ∧ w * Real.sqrt (d : ℝ) = R / 128 ∧
      2 * (w + 13 * r) ≤ R / 4 ∧
      13 * r + w * Real.sqrt (d : ℝ) + R / 8 < R / 4 ∧
      R / 4 + r + w * Real.sqrt (d : ℝ) + R / 8 ≤ R / 2 := by
  have hdR : (3000000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hR : 0 < R := (mul_pos hr hd0).trans_le hrR
  have hs0 : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
  have hs : 1664 ≤ Real.sqrt (d : ℝ) :=
    (Real.le_sqrt (by norm_num) hd0.le).mpr (by nlinarith)
  have hsd : 1664 * Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    nlinarith [Real.sq_sqrt hd0.le]
  have hrsmall : 1000 * r ≤ R := by
    nlinarith [mul_le_mul_of_nonneg_left hdR hr.le]
  have hwidth : 13 * r ≤ R / (128 * Real.sqrt (d : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsd hr.le]
  have he : R / (128 * Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) = R / 128 := by field_simp
  have hwR : R / (128 * Real.sqrt (d : ℝ)) ≤ R / 128 :=
    div_le_div_of_nonneg_left hR.le (by norm_num) (by nlinarith)
  refine ⟨by positivity, hwidth, he, ?_, ?_, ?_⟩
  · linarith
  · rw [he]; linarith
  · rw [he]; linarith

theorem brownian_route_completion_time {d : ℕ} (hd : 1000 ≤ d) {r R Q : ℝ}
    (hr : 1 ≤ r) (hrR : r * (d : ℝ) ≤ R) (hQ : 1 ≤ Q) (hRQ : 16 * Q ≤ R) :
    ((⌈20 * r ^ 2⌉₊ + ⌊(R / (8 * Q)) ^ 2⌋₊ : ℕ) : ℝ) ≤ R ^ 2 / 2 := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hR : 0 < R := by nlinarith
  have hrsmall : 10 * r ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hdR (show 0 ≤ r by linarith)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 10 * r) hrsmall 2
  have hn := (brownian_route_initial_time hr).2
  have hN := (brownian_route_access_time hQ hRQ).2.2.2
  push_cast
  nlinarith

end Capacity
