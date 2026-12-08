import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Tactic

/-!
# The deterministic dyadic step in Lemma 8

The level-set bound is an intermediate premise of these reusable lemmas, not an axiom of the
vacuum model. Lemma7.lean supplies the corrected L-cutoff premise for actual cells;
Lemma8.lean applies this calculation with an explicit small-weight remainder.
-/

noncomputable section

open scoped BigOperators

namespace Capacity

def dyadic (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

theorem dyadic_pos (j : ℕ) : 0 < dyadic j := by
  unfold dyadic
  positivity

theorem dyadic_succ (j : ℕ) : dyadic (j + 1) = dyadic j / 2 := by
  simp [dyadic, pow_succ, div_eq_mul_inv]

theorem dyadic_ratio (j : ℕ) : dyadic j / dyadic (j + 1) = 2 := by
  rw [dyadic_succ]
  field_simp [ne_of_gt (dyadic_pos j)]

theorem dyadic_sum (J : ℕ) : ∑ j ∈ Finset.range J, dyadic j = 2 * (1 - dyadic J) := by
  induction J with
  | zero => simp [dyadic]
  | succ J ih => rw [Finset.sum_range_succ, ih, dyadic_succ]; ring

theorem dyadic_sum_le_two (J : ℕ) : ∑ j ∈ Finset.range J, dyadic j ≤ 2 := by
  rw [dyadic_sum]
  have := dyadic_pos J
  linarith

/-- A pointwise dyadic envelope, including the lowest-weight remainder. -/
theorem dyadic_envelope (q : ℝ) (hq : q ≤ 1) (J : ℕ) :
    q ≤ dyadic J + ∑ j ∈ Finset.range J,
      if dyadic (j + 1) ≤ q then dyadic j else 0 := by
  induction J with
  | zero => simpa [dyadic] using hq
  | succ J ih =>
    rw [Finset.sum_range_succ]
    by_cases h : dyadic (J + 1) ≤ q
    · rw [if_pos h]
      have := dyadic_pos (J + 1)
      linarith
    · rw [if_neg h]
      have hs : 0 ≤ ∑ j ∈ Finset.range J,
          if dyadic (j + 1) ≤ q then dyadic j else 0 := by
        apply Finset.sum_nonneg
        intro j _
        split_ifs
        · exact (dyadic_pos j).le
        · exact le_rfl
      have := lt_of_not_ge h
      linarith

def levelMass {ι : Type*} (s : Finset ι) (q : ι → ℝ) (w p : ℝ) : ℝ := by
  classical
  exact w * ((s.filter (fun i => p ≤ q i)).card : ℝ)

theorem finite_layer_cake {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (w : ℝ) (hw : 0 ≤ w) (hq : ∀ i ∈ s, q i ≤ 1) (J : ℕ) :
    w * ∑ i ∈ s, q i ≤
      dyadic J * (w * s.card) +
        ∑ j ∈ Finset.range J, dyadic j * levelMass s q w (dyadic (j + 1)) := by
  classical
  have h := Finset.sum_le_sum (fun i hi => dyadic_envelope (q i) (hq i hi) J)
  have hmul := mul_le_mul_of_nonneg_left h hw
  calc
    _ ≤ w * ∑ i ∈ s, (dyadic J + ∑ j ∈ Finset.range J,
        if dyadic (j + 1) ≤ q i then dyadic j else 0) := hmul
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro j _
        simp only [levelMass, ← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- A quantitative version of the layer-cake calculation in Lemma 8. -/
theorem finite_capacity_of_levels {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    {w A B : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B) (hq : ∀ i ∈ s, q i ≤ 1)
    (J : ℕ)
    (hlevels : ∀ j ∈ Finset.range J,
      levelMass s q w (dyadic (j + 1)) ≤ A / dyadic (j + 1) + B) :
    w * ∑ i ∈ s, q i ≤ dyadic J * (w * s.card) + 2 * J * A + 2 * B := by
  calc
    _ ≤ dyadic J * (w * s.card) +
        ∑ j ∈ Finset.range J, dyadic j * levelMass s q w (dyadic (j + 1)) :=
      finite_layer_cake s q w hw hq J
    _ ≤ dyadic J * (w * s.card) +
        ∑ j ∈ Finset.range J, dyadic j * (A / dyadic (j + 1) + B) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hlevels j hj) (dyadic_pos j).le
    _ = dyadic J * (w * s.card) + 2 * J * A +
        (∑ j ∈ Finset.range J, dyadic j) * B := by
      have hterm (j : ℕ) : dyadic j * (A / dyadic (j + 1) + B) =
          2 * A + dyadic j * B := by
        calc
          _ = (dyadic j / dyadic (j + 1)) * A + dyadic j * B := by ring
          _ = _ := by rw [dyadic_ratio]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_mul]
      simp only [Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right (dyadic_sum_le_two J) hB
      linarith

end Capacity
