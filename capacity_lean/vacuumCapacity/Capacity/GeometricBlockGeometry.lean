import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic

/-! Deterministic geometry of blocks with durations a,4a,16a,... .
The first block is kept separate to preserve its small initial budget. -/

noncomputable section

open Set
open scoped NNReal

namespace Capacity

def geometricBlockTime (a : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  ∑ j ∈ Finset.range k, a * 4 ^ j

@[simp] theorem geometricBlockTime_zero (a : ℝ≥0) : geometricBlockTime a 0 = 0 := by
  simp [geometricBlockTime]

theorem geometricBlockTime_succ (a : ℝ≥0) (k : ℕ) :
    geometricBlockTime a (k + 1) = geometricBlockTime a k + a * 4 ^ k := by
  simp [geometricBlockTime, Finset.sum_range_succ]

theorem geometricBlockTime_increment (a : ℝ≥0) (k : ℕ) :
    geometricBlockTime a (k + 1) - geometricBlockTime a k = a * 4 ^ k := by
  rw [geometricBlockTime_succ, add_tsub_cancel_left]

theorem geometricBlockTime_strictMono {a : ℝ≥0} (ha : 0 < a) :
    StrictMono (geometricBlockTime a) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [geometricBlockTime_succ]
  exact lt_add_of_pos_right _ (mul_pos ha (pow_pos (by norm_num) _))

/-- The geometric-series identity without truncated subtraction. -/
theorem geometricBlockTime_identity (a : ℝ≥0) (k : ℕ) :
    3 * (geometricBlockTime a k : ℝ) + a = (a : ℝ) * 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [geometricBlockTime_succ, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_pow, NNReal.coe_ofNat, pow_succ]
    nlinarith

/-- After the initial block, the next duration is at most four times
the elapsed time. -/
theorem geometricBlockTime_duration_le {a : ℝ≥0} (ha : 0 < a)
    {j : ℕ} (hj : 1 ≤ j) :
    (a : ℝ) * 4 ^ j ≤ 4 * (geometricBlockTime a j : ℝ) := by
  have hmin := (geometricBlockTime_strictMono ha).monotone hj
  have hmin' : (a : ℝ) ≤ geometricBlockTime a j := by
    exact_mod_cast (show a ≤ geometricBlockTime a j by simpa [geometricBlockTime_succ] using hmin)
  nlinarith [geometricBlockTime_identity a j]

/-- Every covered time belongs to a block, including the final endpoint. -/
theorem geometricBlockTime_cover {a : ℝ≥0} {k : ℕ} (hk : 0 < k)
    (s : ℝ≥0) (hs : s ≤ geometricBlockTime a k) :
    ∃ j < k, geometricBlockTime a j ≤ s ∧ s ≤ geometricBlockTime a (j + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      exact ⟨0, by omega, by simp, hs⟩
    · by_cases hsk : s ≤ geometricBlockTime a k
      · obtain ⟨j, hj, hl, hr⟩ := ih (Nat.pos_of_ne_zero hk0) hsk
        exact ⟨j, Nat.lt_succ_of_lt hj, hl, hr⟩
      · exact ⟨k, Nat.lt_succ_self k, le_of_not_ge hsk, hs⟩

variable {E : Type*} [NormedAddCommGroup E] {X : ℝ≥0 → E}

/-- The sum of all earlier increment radii is bounded by the geometric
sum A*(2^j-1), written without subtraction. -/
theorem geometric_blocks_endpoint_bound {a : ℝ≥0} {A : ℝ} {k : ℕ}
    (hzero : X 0 = 0)
    (hblocks : ∀ j < k, ∀ s ≤ a * 4 ^ j,
      ‖X (geometricBlockTime a j + s) - X (geometricBlockTime a j)‖ ≤ A * 2 ^ j)
    {j : ℕ} (hj : j ≤ k) :
    ‖X (geometricBlockTime a j)‖ + A ≤ A * 2 ^ j := by
  induction j with
  | zero => simp [hzero]
  | succ j ih =>
    have hp := ih (Nat.le_trans (Nat.le_succ j) hj)
    have hd := hblocks j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj) (a * 4 ^ j) le_rfl
    rw [← geometricBlockTime_succ] at hd
    have hnorm : ‖X (geometricBlockTime a (j + 1))‖ ≤
        ‖X (geometricBlockTime a j)‖ +
          ‖X (geometricBlockTime a (j + 1)) - X (geometricBlockTime a j)‖ := by
      calc
        _ = ‖X (geometricBlockTime a j) +
            (X (geometricBlockTime a (j + 1)) - X (geometricBlockTime a j))‖ := by
          congr 1
          abel
        _ ≤ _ := norm_add_le _ _
    rw [pow_succ]
    linarith

/-- Geometric increment bounds imply a linear squared-radius envelope.
The small intercept A^2 comes from the sharper first-block bound. -/
theorem geometric_blocks_envelope {a : ℝ≥0} (ha : 0 < a)
    {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 ≤ β) (hscale : A ^ 2 = β * (a : ℝ))
    {k : ℕ} (hzero : X 0 = 0)
    (hblocks : ∀ j < k, ∀ s ≤ a * 4 ^ j,
      ‖X (geometricBlockTime a j + s) - X (geometricBlockTime a j)‖ ≤ A * 2 ^ j)
    (s : ℝ≥0) (hs : s ≤ geometricBlockTime a k) :
    ‖X s‖ ^ 2 ≤ β * a + 16 * β * s := by
  by_cases hk : k = 0
  · subst k
    have hsz : s = 0 := le_antisymm (by simpa using hs) zero_le
    simp only [hsz, hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, NNReal.coe_zero, mul_zero, add_zero]
    positivity
  obtain ⟨j, hj, hjl, hjr⟩ := geometricBlockTime_cover (Nat.pos_of_ne_zero hk) s hs
  have hds : s - geometricBlockTime a j ≤ a * 4 ^ j := by
    apply tsub_le_iff_right.mpr
    simpa only [geometricBlockTime_succ, add_comm] using hjr
  have hd := hblocks j hj (s - geometricBlockTime a j) hds
  rw [add_tsub_cancel_of_le hjl] at hd
  by_cases hj0 : j = 0
  · subst j
    simp only [geometricBlockTime_zero, hzero, sub_zero, pow_zero, mul_one] at hd
    have hsq : ‖X s‖ ^ 2 ≤ A ^ 2 := sq_le_sq₀ (norm_nonneg _) hA |>.mpr hd
    rw [hscale] at hsq
    exact hsq.trans (le_add_of_nonneg_right (by positivity))
  have hp := geometric_blocks_endpoint_bound hzero hblocks hj.le
  have hnorm : ‖X s‖ ≤ 2 * A * 2 ^ j := by
    have htri : ‖X s‖ ≤ ‖X (geometricBlockTime a j)‖ + ‖X s - X (geometricBlockTime a j)‖ := by
      calc
        _ = ‖X (geometricBlockTime a j) + (X s - X (geometricBlockTime a j))‖ := by
          congr 1
          abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hsq : ‖X s‖ ^ 2 ≤ (2 * A * 2 ^ j) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hpow : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hsq' : ‖X s‖ ^ 2 ≤ 4 * β * (a : ℝ) * 4 ^ j := by
    nlinarith [hscale, hpow]
  have ht := geometricBlockTime_duration_le ha (Nat.one_le_iff_ne_zero.mpr hj0)
  have ht' : (a : ℝ) * 4 ^ j ≤ 4 * s := ht.trans (mul_le_mul_of_nonneg_left (show (geometricBlockTime a j : ℝ) ≤ s from hjl) (by norm_num))
  have hprod := mul_le_mul_of_nonneg_left ht' (show 0 ≤ 4 * β by positivity)
  nlinarith [show 0 ≤ β * (a : ℝ) by positivity]

end Capacity
