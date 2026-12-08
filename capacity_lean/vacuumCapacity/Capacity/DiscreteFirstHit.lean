import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Finite first-hit decomposition and endpoint charging. The numerical
charging premise is discharged from the Brownian law in its application. -/

noncomputable section
open MeasureTheory Set
namespace Capacity

variable {Ω E : Type*}

def discreteFirstHitCell (X : ℕ → Ω → E) (S : Set E) (a n : ℕ) : Set Ω :=
  {ω | a ≤ n ∧ X n ω ∈ S ∧ ∀ k, a ≤ k → k < n → X k ω ∉ S}

theorem discreteFirstHitCell_disjoint (X : ℕ → Ω → E) (S : Set E) (a : ℕ)
    {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (discreteFirstHitCell X S a m) (discreteFirstHitCell X S a n) := by
  apply disjoint_left.mpr
  intro ω hm hn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hn.2.2 m hm.1 h hm.2.1
  · exact hm.2.2 n hn.1 h hn.2.1

theorem discreteFirstHitCell_union (X : ℕ → Ω → E) (S : Set E) (a b : ℕ) :
    (⋃ n ∈ Finset.range (b + 1), discreteFirstHitCell X S a n) =
      {ω | ∃ n, a ≤ n ∧ n ≤ b ∧ X n ω ∈ S} := by
  classical
  ext ω
  simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, hc⟩
    exact ⟨n, hc.1, by omega, hc.2.1⟩
  · rintro ⟨n, han, hnb, hn⟩
    have he : ∃ k, a ≤ k ∧ X k ω ∈ S := ⟨n, han, hn⟩
    refine ⟨Nat.find he, ?_, (Nat.find_spec he).1, (Nat.find_spec he).2, ?_⟩
    · have hmin := Nat.find_min' he ⟨han, hn⟩
      omega
    · intro k hak hkn hk
      exact Nat.find_min he hkn ⟨hak, hk⟩

theorem discreteFirstHitCell_measurable [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {S : Set E} (hS : MeasurableSet S) (a n : ℕ)
    (hX : ∀ k ≤ n, Measurable (X k)) : MeasurableSet (discreteFirstHitCell X S a n) := by
  have heq : discreteFirstHitCell X S a n =
      ({ω | a ≤ n} ∩ X n ⁻¹' S) ∩ (⋃ k ∈ Finset.Ico a n, X k ⁻¹' S)ᶜ := by
    ext ω
    simp [discreteFirstHitCell, Finset.mem_Ico, and_assoc]
  rw [heq]
  apply ((MeasurableSet.const _).inter ((hX n le_rfl) hS)).inter
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro hk
  exact (hX k (Finset.mem_Ico.mp hk).2.le) hS

/-- Sum disjoint first-hit cells, each of which has a known chance to be
charged to one common endpoint event. -/
theorem discrete_first_hit_endpoint_charge [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → E} {S : Set E}
    (hS : MeasurableSet S) (a b : ℕ) (hX : ∀ n, Measurable (X n))
    (F : Set Ω) (G : ℕ → Set Ω) (hG : ∀ n, MeasurableSet (G n)) {q : ℝ}
    (hcharge : ∀ n ≤ b, q * P.real (discreteFirstHitCell X S a n) ≤
      P.real (discreteFirstHitCell X S a n ∩ G n))
    (hsub : ∀ n ≤ b, discreteFirstHitCell X S a n ∩ G n ⊆ F) :
    q * P.real {ω | ∃ n, a ≤ n ∧ n ≤ b ∧ X n ω ∈ S} ≤ P.real F := by
  classical
  let C := discreteFirstHitCell X S a
  have hCm n : MeasurableSet (C n) := discreteFirstHitCell_measurable hS a n (fun k _ ↦ hX k)
  have hCd : (↑(Finset.range (b + 1)) : Set ℕ).PairwiseDisjoint C := by
    intro i _ j _ hij
    exact discreteFirstHitCell_disjoint X S a hij
  have hCGd : (↑(Finset.range (b + 1)) : Set ℕ).PairwiseDisjoint (fun n ↦ C n ∩ G n) := by
    intro i hi j hj hij
    exact (hCd hi hj hij).mono inter_subset_left inter_subset_left
  have hCeq : P.real {ω | ∃ n, a ≤ n ∧ n ≤ b ∧ X n ω ∈ S} =
      ∑ n ∈ Finset.range (b + 1), P.real (C n) := by
    rw [← discreteFirstHitCell_union X S a b]
    exact measureReal_biUnion_finset hCd (fun n _ ↦ hCm n)
  rw [hCeq, Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ Finset.range (b + 1), P.real (C n ∩ G n) :=
      Finset.sum_le_sum fun n hn ↦ hcharge n (by simpa using (Finset.mem_range.mp hn))
    _ = P.real (⋃ n ∈ Finset.range (b + 1), C n ∩ G n) :=
      (measureReal_biUnion_finset hCGd (fun n _ ↦ (hCm n).inter (hG n))).symm
    _ ≤ P.real F := measureReal_mono (by
      intro ω hω
      obtain ⟨n, hω⟩ := mem_iUnion.mp hω
      obtain ⟨hn, hω⟩ := mem_iUnion.mp hω
      exact hsub n (by simpa using (Finset.mem_range.mp hn)) hω)

end Capacity
