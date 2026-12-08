import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Geometric iteration over the first visits separated by a fixed delay,
as used in Lemma 2.3. A visit event can include survival up to that time. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity.Paper62

private def firstVisitAfter {Ω : Type*} (V : ℕ → Set Ω) (b i : ℕ) : Set Ω :=
  {w | b ≤ i ∧ w ∈ V i ∧ ∀ j, b ≤ j → j < i → w ∉ V j}

/-- Time of the first positive visit (index zero), followed by the first
visits at least `L` steps after their predecessor. -/
def separatedVisit {Ω : Type*} (V : ℕ → Set Ω) (L : ℕ) : ℕ → ℕ → Set Ω
  | 0, i => firstVisitAfter V 1 i
  | k+1, i => ⋃ t ∈ Finset.range i, separatedVisit V L k t ∩ firstVisitAfter V (t+L) i

private theorem firstVisit_unique {Ω : Type*} {V : ℕ → Set Ω} {w : Ω} {b i j : ℕ}
    (hi : w ∈ firstVisitAfter V b i) (hj : w ∈ firstVisitAfter V b j) : i = j := by
  obtain ⟨hbi,hi,hprev⟩ := hi
  obtain ⟨hbj,hj,hprev'⟩ := hj
  exact le_antisymm (le_of_not_gt (fun h => hprev j hbj h hj))
    (le_of_not_gt (fun h => hprev' i hbi h hi))

theorem separatedVisit_unique {Ω : Type*} (V : ℕ → Set Ω) (L k : ℕ) {w : Ω} :
    ∀ {i j}, w ∈ separatedVisit V L k i → w ∈ separatedVisit V L k j → i = j := by
  induction k with
  | zero => exact fun hi hj => firstVisit_unique hi hj
  | succ k ih =>
    intro i j hi hj
    obtain ⟨s,_,hs,hi⟩ := mem_iUnion₂.mp hi
    obtain ⟨t,_,ht,hj⟩ := mem_iUnion₂.mp hj
    obtain rfl := ih hs ht
    exact firstVisit_unique hi hj

theorem separatedVisit_subset {Ω : Type*} {V : ℕ → Set Ω} {L k i : ℕ} :
    separatedVisit V L k i ⊆ {w | 0 < i ∧ w ∈ V i} := by
  cases k with
  | zero => exact fun _ h => ⟨h.1,h.2.1⟩
  | succ k =>
    intro w hw
    obtain ⟨t,ht,_,h⟩ := mem_iUnion₂.mp hw
    exact ⟨Nat.zero_lt_of_lt (Finset.mem_range.mp ht), h.2.1⟩

private theorem firstVisit_measurable {Ω : Type*} (F : ℕ → MeasurableSpace Ω) (hF : Monotone F)
    {V : ℕ → Set Ω} (hV : ∀ i, MeasurableSet[F i] (V i)) (b i : ℕ) :
    MeasurableSet[F i] (firstVisitAfter V b i) := by
  let := F i
  by_cases h : b ≤ i
  · have he : firstVisitAfter V b i = V i \ ⋃ j ∈ Finset.Ico b i, V j := by
      ext w; simp [firstVisitAfter,h]
    rw [he]
    exact (hV i).diff (Finset.measurableSet_biUnion _ (fun j hj => hF (Finset.mem_Ico.mp hj).2.le _ (hV j)))
  · have he : firstVisitAfter V b i = ∅ := by ext; simp [firstVisitAfter,h]
    rw [he]; exact MeasurableSet.empty

theorem separatedVisit_measurable {Ω : Type*} (F : ℕ → MeasurableSpace Ω) (hF : Monotone F)
    {V : ℕ → Set Ω} (hV : ∀ i, MeasurableSet[F i] (V i)) (L k i : ℕ) :
    MeasurableSet[F i] (separatedVisit V L k i) := by
  induction k generalizing i with
  | zero => exact firstVisit_measurable F hF hV 1 i
  | succ k ih =>
    let := F i
    exact Finset.measurableSet_biUnion _ (fun t ht =>
      (hF (Finset.mem_range.mp ht).le _ (ih t)).inter (firstVisit_measurable F hF hV _ _))

/-- If, on every observed event inside a positive visit, a further visit
after the delay costs at most `δ`, the probability of at least `k+1`
selected visits through `n` is at most `δ^k`. -/
theorem separatedVisit_geometric {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω)
    (hF : Monotone F) (hFm : ∀ i, F i ≤ mΩ) {V : ℕ → Set Ω}
    (hV : ∀ i, MeasurableSet[F i] (V i)) (L n : ℕ) (δ : ℝ≥0∞)
    (htrial : ∀ t ≤ n, ∀ B : Set Ω, MeasurableSet[F t] B → B ⊆ {w | 0 < t ∧ w ∈ V t} →
      μ (B ∩ ⋃ i ∈ Finset.Icc (t+L) n, V i) ≤ δ * μ B) (k : ℕ) :
    μ (⋃ i ∈ Finset.range (n+1), separatedVisit V L k i) ≤ δ^k := by
  let I := Finset.range (n+1)
  let S := separatedVisit V L
  induction k with
  | zero => simpa only [pow_zero] using (prob_le_one : μ (⋃ i ∈ I, S 0 i) ≤ 1)
  | succ k ih =>
    let R (t : ℕ) := S k t ∩ ⋃ i ∈ Finset.Icc (t+L) n, V i
    have hsub : (⋃ i ∈ I, S (k+1) i) ⊆ ⋃ t ∈ I, R t := by
      intro w hw
      obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp hw
      obtain ⟨t,ht,hprev,hv⟩ := mem_iUnion₂.mp hw
      have htn := Finset.mem_range.mp ht
      have hin := Finset.mem_range.mp hi
      exact mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr (by omega), hprev,
        mem_iUnion₂.mpr ⟨i,Finset.mem_Icc.mpr ⟨hv.1,by omega⟩,hv.2.1⟩⟩
    have hsum := (measure_biUnion_finset_le (μ := μ) I R).trans (Finset.sum_le_sum
      (fun t ht => htrial t (by have := Finset.mem_range.mp ht; omega) (S k t)
        (separatedVisit_measurable F hF hV L k t) separatedVisit_subset))
    have hdis : (I : Set ℕ).PairwiseDisjoint (S k) := by
      intro i _ j _ hij
      exact disjoint_left.mpr fun _ hi hj => hij (separatedVisit_unique V L k hi hj)
    rw [← Finset.mul_sum, ← measure_biUnion_finset hdis
      (fun i _ => hFm i _ (separatedVisit_measurable F hF hV L k i))] at hsum
    exact ((measure_mono hsub).trans hsum).trans ((mul_le_mul_right ih δ).trans_eq (pow_succ' δ k).symm)

end Capacity.Paper62
