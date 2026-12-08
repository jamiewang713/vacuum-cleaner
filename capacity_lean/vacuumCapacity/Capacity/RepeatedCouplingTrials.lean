import Capacity.NoiseFiltration
import Capacity.SelectedFailureBound

/-! Failed attempts are known at the next separated stopping time. This
bookkeeping allows conditional success estimates to be iterated without
assuming independence or existence of every attempt. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace Capacity

def allAttemptsFailed {Ξ : Type*} (τ : ℕ → Ξ → ℕ∞) (F : ℕ → Set Ξ) (N : ℕ) : Set Ξ :=
  {p | ∀ i < N, ∃ t : ℕ, τ i p = (t : ℕ∞) ∧ p ∈ F t}

theorem allAttemptsFailed_zero {Ξ : Type*} (τ : ℕ → Ξ → ℕ∞) (F : ℕ → Set Ξ) :
    allAttemptsFailed τ F 0 = univ := by simp [allAttemptsFailed]

theorem allAttemptsFailed_succ {Ξ : Type*} (τ : ℕ → Ξ → ℕ∞) (F : ℕ → Set Ξ) (N : ℕ) :
    allAttemptsFailed τ F (N + 1) =
      {p | p ∈ allAttemptsFailed τ F N ∧ ∃ t : ℕ, τ N p = (t : ℕ∞) ∧ p ∈ F t} := by
  ext p
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h N (by omega)⟩
  · rintro ⟨h, hN⟩ i hi
    by_cases heq : i = N
    · simpa only [heq] using hN
    · exact h i (by omega)

theorem allAttemptsFailed_measurable_at_next
    {Ξ : Type*} [m : MeasurableSpace Ξ] (f : Filtration ℕ m)
    (τ : ℕ → Ξ → ℕ∞) (hτ : ∀ i, IsStoppingTime f (τ i))
    (F : ℕ → Set Ξ) (H : ℕ) (hF : ∀ t, MeasurableSet[f (t + H)] (F t))
    (hsep : ∀ i j, i < j → ∀ p (s t : ℕ), τ i p = (s : ℕ∞) →
      τ j p = (t : ℕ∞) → s + H ≤ t) (N t : ℕ) :
    MeasurableSet[f t] (allAttemptsFailed τ F N ∩ {p | τ N p = (t : ℕ∞)}) := by
  let R := fun i => {p | ∃ s : ℕ, s + H ≤ t ∧ τ i p = (s : ℕ∞) ∧ p ∈ F s}
  have hR (i : ℕ) : MeasurableSet[f t] (R i) := by
    let : MeasurableSpace Ξ := f t
    simp only [R, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro s
    by_cases hs : s + H ≤ t
    · simp only [hs, true_and]
      exact (f.mono (by omega) _ ((hτ i).measurableSet_eq s)).inter (f.mono hs _ (hF s))
    · simp only [hs, false_and, ofPred_false]
      exact MeasurableSet.empty
  have heq : allAttemptsFailed τ F N ∩ {p | τ N p = (t : ℕ∞)} =
      {p | ∀ i < N, p ∈ R i} ∩ {p | τ N p = (t : ℕ∞)} := by
    ext p
    constructor
    · rintro ⟨hp, ht⟩
      refine ⟨?_, ht⟩
      intro i hi
      obtain ⟨s, hs, hf⟩ := hp i hi
      exact ⟨s, hsep i N hi p s t hs ht, hs, hf⟩
    · rintro ⟨hp, ht⟩
      refine ⟨?_, ht⟩
      intro i hi
      obtain ⟨s, _, hs, hf⟩ := hp i hi
      exact ⟨s, hs, hf⟩
  rw [heq]
  apply MeasurableSet.inter _ ((hτ N).measurableSet_eq t)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => hR i))

theorem allAttemptsFailed_measurable_of_resolved
    {Ξ : Type*} [m : MeasurableSpace Ξ] (f : Filtration ℕ m)
    (τ : ℕ → Ξ → ℕ∞) (hτ : ∀ i, IsStoppingTime f (τ i))
    (F : ℕ → Set Ξ) (R : ℕ → ℕ → Set Ξ)
    (hR : ∀ s t, MeasurableSet[f t] (R s t))
    (hsub : ∀ s t, R s t ⊆ F s)
    (hresolved : ∀ i j, i < j → ∀ p (s t : ℕ), τ i p = (s : ℕ∞) →
      τ j p = (t : ℕ∞) → p ∈ F s → s ≤ t ∧ p ∈ R s t) (N t : ℕ) :
    MeasurableSet[f t] (allAttemptsFailed τ F N ∩ {p | τ N p = (t : ℕ∞)}) := by
  let V := fun i => {p | ∃ s : ℕ, s ≤ t ∧ τ i p = (s : ℕ∞) ∧ p ∈ R s t}
  have hV (i : ℕ) : MeasurableSet[f t] (V i) := by
    let : MeasurableSpace Ξ := f t
    simp only [V, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro s
    by_cases hs : s ≤ t
    · simp only [hs, true_and]
      exact (f.mono hs _ ((hτ i).measurableSet_eq s)).inter (hR s t)
    · simp only [hs, false_and, ofPred_false]
      exact MeasurableSet.empty
  have heq : allAttemptsFailed τ F N ∩ {p | τ N p = (t : ℕ∞)} =
      {p | ∀ i < N, p ∈ V i} ∩ {p | τ N p = (t : ℕ∞)} := by
    ext p
    constructor
    · rintro ⟨hp, ht⟩
      refine ⟨?_, ht⟩
      intro i hi
      obtain ⟨s, hs, hf⟩ := hp i hi
      have hr := hresolved i N hi p s t hs ht hf
      exact ⟨s, hr.1, hs, hr.2⟩
    · rintro ⟨hp, ht⟩
      refine ⟨?_, ht⟩
      intro i hi
      obtain ⟨s, _, hs, hr⟩ := hp i hi
      exact ⟨s, hs, hsub s t hr⟩
  rw [heq]
  apply MeasurableSet.inter _ ((hτ N).measurableSet_eq t)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => hV i))

end Capacity
