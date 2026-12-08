import Paper62.SeparatedVisits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! Counting visits by the selected times of Lemma 2.3. -/

noncomputable section
open Set
open scoped Classical

namespace Capacity.Paper62

private theorem visit_covered {Ω : Type*} (V : ℕ → Set Ω) {L : ℕ} (hL : 0 < L)
    (w : Ω) (t : ℕ) (ht : 0 < t) (hv : w ∈ V t) :
    ∃ k i, w ∈ separatedVisit V L k i ∧ i ≤ t ∧ t < i+L := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    let J := (Finset.Ico 1 t).filter (fun j => w ∈ V j)
    by_cases hJ : J.Nonempty
    · let m := J.max' hJ
      obtain ⟨hm,hv'⟩ := Finset.mem_filter.mp (J.max'_mem hJ)
      obtain ⟨hm₀,hmt⟩ := Finset.mem_Ico.mp hm
      obtain ⟨k,i,hs,him,hmi⟩ := ih m hmt hm₀ hv'
      by_cases ht' : t < i+L
      · exact ⟨k,i,hs,him.trans hmt.le,ht'⟩
      · refine ⟨k+1,t,mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (him.trans_lt hmt),hs,
          Nat.le_of_not_gt ht',hv,?_⟩,le_rfl,by omega⟩
        intro j hij hjt hj
        have hj' : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hjt⟩,hj⟩
        have : j ≤ m := J.le_max' j hj'
        omega
    · refine ⟨0,t,⟨ht,hv,?_⟩,le_rfl,by omega⟩
      intro j hj hjt hv'
      exact hJ ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj,hjt⟩,hv'⟩⟩

private theorem earlier_selected {Ω : Type*} {V : ℕ → Set Ω} {L : ℕ} {w : Ω} {k m i : ℕ}
    (hk : k ≤ m) (hs : w ∈ separatedVisit V L m i) :
    ∃ t ≤ i, w ∈ separatedVisit V L k t := by
  induction m generalizing i with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; exact ⟨i,le_rfl,hs⟩
  | succ m ih =>
    rcases hk.lt_or_eq with hk | rfl
    · obtain ⟨j,hj,hprev,_⟩ := mem_iUnion₂.mp hs
      obtain ⟨t,ht,hs'⟩ := ih (by omega) hprev
      exact ⟨t,ht.trans (Finset.mem_range.mp hj).le,hs'⟩
    · exact ⟨i,le_rfl,hs⟩

/-- Without a `(k+1)`st selected visit by time `n`, at most `kL` positive
eligible visits have occurred. This bound counts time indices with multiplicity. -/
theorem card_visits_le_of_no_separatedVisit {Ω : Type*} (V : ℕ → Set Ω) {L : ℕ} (hL : 0 < L)
    (w : Ω) (n k : ℕ) (h : ∀ i ≤ n, w ∉ separatedVisit V L k i) :
    ((Finset.Icc 1 n).filter (fun t => w ∈ V t)).card ≤ k*L := by
  let b (q : ℕ) := if ex : ∃ i, w ∈ separatedVisit V L q i then Nat.find ex else 0
  let U (q : ℕ) := Finset.Ico (b q) (b q + L)
  have hsub : (Finset.Icc 1 n).filter (fun t => w ∈ V t) ⊆ (Finset.range k).biUnion U := by
    intro t ht
    obtain ⟨ht,hv⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht₀,htn⟩ := Finset.mem_Icc.mp ht
    obtain ⟨q,i,hs,hit,hti⟩ := visit_covered V hL w t ht₀ hv
    have hq : q < k := by
      by_contra! h'
      obtain ⟨j,hj,hs'⟩ := earlier_selected h' hs
      exact h j (hj.trans (hit.trans htn)) hs'
    have hex : ∃ i, w ∈ separatedVisit V L q i := ⟨i,hs⟩
    have hb : b q = i := by
      simp only [b,dif_pos hex]
      exact separatedVisit_unique V L q (Nat.find_spec hex) hs
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_range.mpr hq,by simpa [U,hb] using And.intro hit hti⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans_eq (by simp [U]))

/-- Include the two endpoints of a stopped prefix. At each strictly
intermediate time a visit must be eligible for the selection. -/
theorem card_stopped_visits_le {Ω : Type*} (V : ℕ → Set Ω) {L : ℕ} (hL : 0 < L)
    (w : Ω) {n t : ℕ} (ht : t ≤ n) (k : ℕ) (P : ℕ → Prop)
    (hpre : ∀ i, 0 < i → i < t → P i → w ∈ V i)
    (h : ∀ i ≤ n, w ∉ separatedVisit V L k i) :
    ((Finset.range (t+1)).filter P).card ≤ k*L+2 := by
  let I := (Finset.Icc 1 n).filter (fun i => w ∈ V i)
  have hsub : (Finset.range (t+1)).filter P ⊆ insert 0 (insert t I) := by
    intro i hi
    obtain ⟨hit,hP⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hit
    by_cases h₀ : i = 0
    · simp [h₀]
    by_cases he : i = t
    · simp [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hpre i (by omega) (by omega) hP⟩))
  have h₁ := Finset.card_insert_le 0 (insert t I)
  have h₂ := Finset.card_insert_le t I
  have h₃ : I.card ≤ k*L := card_visits_le_of_no_separatedVisit V hL w n k h
  have := Finset.card_le_card hsub
  omega

end Capacity.Paper62
