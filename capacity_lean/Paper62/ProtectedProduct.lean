import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

/-! The finite partition estimate in the one-query Bellman argument
of Proposition 3.1. The inputs are the single-region value drops. -/

open Finset
namespace Capacity.Paper62

private theorem product_drop {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a b v : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i) (hv : ∀ i ∈ S, 0 ≤ v i)
    (h : ∀ i ∈ S, b i + v i ≤ a i) :
    (∏ i ∈ S, b i) + ∑ i ∈ S, v i * ∏ j ∈ S.erase i, b j ≤ ∏ i ∈ S, a i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    have hs {i : ι} (hi : i ∈ S) : i ∈ insert k S := Finset.mem_insert_of_mem hi
    have ih' := ih (fun i hi => hb i (hs hi)) (fun i hi => hv i (hs hi)) (fun i hi => h i (hs hi))
    have ha (i) (hi : i ∈ insert k S) : b i ≤ a i := (le_add_of_nonneg_right (hv i hi)).trans (h i hi)
    have hprod : ∏ i ∈ S, b i ≤ ∏ i ∈ S, a i := prod_le_prod (fun i hi => hb i (hs hi)) (fun i hi => ha i (hs hi))
    have hsum : (∑ i ∈ S, v i * ∏ j ∈ (insert k S).erase i, b j) =
        b k * ∑ i ∈ S, v i * ∏ j ∈ S.erase i, b j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hk).symm,prod_insert (notMem_mono (erase_subset ..) hk)]
      ring
    rw [prod_insert hk,prod_insert hk,sum_insert hk,erase_insert hk,hsum]
    calc
      _ = b k * ((∏ i ∈ S, b i) + ∑ i ∈ S, v i * ∏ j ∈ S.erase i, b j) + v k * ∏ i ∈ S, b i := by ring
      _ ≤ b k * (∏ i ∈ S, a i) + v k * ∏ i ∈ S, a i := by
        exact add_le_add (mul_le_mul_of_nonneg_left ih' (hb k (mem_insert_self ..)))
          (mul_le_mul_of_nonneg_left hprod (hv k (mem_insert_self ..)))
      _ = (b k+v k) * ∏ i ∈ S, a i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h k (mem_insert_self ..))
        (prod_nonneg fun i hi => (hb i (hs hi)).trans (ha i (hs hi)))

/-- On each partition cell the single-region Bellman inequalities
control the sum over possible winning regions, with all other values
taken at the right endpoint. The terminal product pays for no discovery. -/
theorem protected_product_partition {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F ν : ℕ → ι → ℝ) (m : ℕ) (hF : ∀ k ≤ m, ∀ i ∈ S, 0 ≤ F k i)
    (hν : ∀ k < m, ∀ i ∈ S, 0 ≤ ν k i) (h : ∀ k < m, ∀ i ∈ S, F (k+1) i + ν k i ≤ F k i) :
    (∏ i ∈ S, F m i) +
      ∑ k ∈ range m, ∑ i ∈ S, ν k i * ∏ j ∈ S.erase i, F (k+1) j ≤ ∏ i ∈ S, F 0 i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun k hk => hF k (by omega)) (fun k hk => hν k (by omega)) (fun k hk => h k (by omega))
    have hlast := product_drop S (F m) (F (m+1)) (ν m) (hF _ le_rfl) (hν m (by omega)) (h m (by omega))
    rw [sum_range_succ]
    linarith

end Capacity.Paper62
