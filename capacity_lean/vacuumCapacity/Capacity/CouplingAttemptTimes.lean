import Mathlib.Probability.Process.Stopping

/-! The first-good-time / first-disagreement schedule used in concatenation.
Missing events have time infinity. Neither existence of good times nor a
success probability is built into this construction. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace Capacity

/-- Times beyond the comparison horizon are not counted as attempts. -/
def censoredTime {Ξ : Type*} (τ : Ξ → WithTop ℕ) (T : ℕ) (p : Ξ) : WithTop ℕ :=
  if τ p ≤ (T : WithTop ℕ) then τ p else ⊤

theorem censoredTime_eq_iff {Ξ : Type*} (τ : Ξ → WithTop ℕ) (T : ℕ) (p : Ξ) (t : ℕ) :
    censoredTime τ T p = t ↔ τ p = t ∧ t ≤ T := by
  by_cases h : τ p ≤ (T : WithTop ℕ)
  · simp only [censoredTime, if_pos h]
    constructor
    · intro ht
      rw [ht] at h
      exact ⟨ht, WithTop.coe_le_coe.mp h⟩
    · exact And.left
  · simp only [censoredTime, if_neg h]
    constructor
    · intro ht
      exact False.elim (WithTop.top_ne_coe ht)
    · rintro ⟨ht, htT⟩
      exact False.elim (h (by rw [ht]; exact_mod_cast htT))

theorem censoredTime_le_iff {Ξ : Type*} (τ : Ξ → WithTop ℕ) (T : ℕ) (p : Ξ) (t : ℕ) :
    censoredTime τ T p ≤ t ↔ τ p ≤ (min t T : ℕ) := by
  by_cases h : τ p ≤ (T : WithTop ℕ)
  · simp only [censoredTime, if_pos h]
    by_cases htT : t ≤ T
    · rw [min_eq_left htT]
    · rw [min_eq_right (le_of_not_ge htT)]
      exact ⟨fun _ => h, fun _ => h.trans (WithTop.coe_le_coe.mpr (le_of_not_ge htT))⟩
  · simp only [censoredTime, if_neg h]
    constructor
    · intro ht
      exact False.elim ((ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) ht) rfl)
    · intro ht
      exact False.elim (h (ht.trans (WithTop.coe_le_coe.mpr (min_le_right t T))))

theorem isStoppingTime_censoredTime {Ξ : Type*} [m : MeasurableSpace Ξ]
    (f : Filtration ℕ m) (τ : Ξ → WithTop ℕ) (hτ : IsStoppingTime f τ) (T : ℕ) :
    IsStoppingTime f (censoredTime τ T) := by
  intro t
  change MeasurableSet[f t] {p | censoredTime τ T p ≤ t}
  simp only [censoredTime_le_iff]
  exact f.mono (min_le_left t T) _ (hτ.measurableSet_le (min t T))

def firstEventTime (P : ℕ → Prop) : WithTop ℕ :=
  if h : ∃ t, P t then (Nat.find h : ℕ) else ⊤

theorem firstEventTime_le_iff (P : ℕ → Prop) (t : ℕ) :
    firstEventTime P ≤ t ↔ ∃ s ≤ t, P s := by
  unfold firstEventTime
  split_ifs with h
  · constructor
    · intro hs
      exact ⟨Nat.find h, WithTop.coe_le_coe.mp hs, Nat.find_spec h⟩
    · rintro ⟨s, hs, hp⟩
      exact WithTop.coe_le_coe.mpr ((Nat.find_min' h hp).trans hs)
  · have hn : ¬ ∃ s ≤ t, P s := by
      rintro ⟨s, _, hp⟩
      exact h ⟨s, hp⟩
    simp [hn]

theorem firstEventTime_spec (P : ℕ → Prop) {t : ℕ}
    (ht : firstEventTime P = t) : P t := by
  unfold firstEventTime at ht
  split_ifs at ht with h
  · have heq : Nat.find h = t := WithTop.coe_injective ht
    exact heq ▸ Nat.find_spec h
  · exact False.elim (WithTop.top_ne_coe ht)

theorem firstEventTime_le_of_mem (P : ℕ → Prop) {t : ℕ} (ht : P t) :
    firstEventTime P ≤ t :=
  (firstEventTime_le_iff P t).mpr ⟨t, le_rfl, ht⟩

theorem isStoppingTime_firstEventTime {Ξ : Type*} [m : MeasurableSpace Ξ]
    (f : Filtration ℕ m) (P : ℕ → Ξ → Prop)
    (hP : ∀ t, MeasurableSet[f t] {p | P t p}) :
    IsStoppingTime f (fun p => firstEventTime (fun t => P t p)) := by
  intro t
  change MeasurableSet[f t] {p | firstEventTime (fun s => P s p) ≤ t}
  simp only [firstEventTime_le_iff, Set.ofPred_exists]
  let : MeasurableSpace Ξ := f t
  apply MeasurableSet.iUnion
  intro s
  by_cases hs : s ≤ t
  · simp only [hs, true_and]
    exact f.mono hs _ (hP s)
  · simp only [hs, false_and, ofPred_false]
    exact MeasurableSet.empty

def nextGoodTime {Ξ : Type*} (G : ℕ → Set Ξ) (τ : Ξ → WithTop ℕ) (p : Ξ) : WithTop ℕ :=
  firstEventTime (fun t => τ p < (t : WithTop ℕ) ∧ p ∈ G t)

def firstDisagreementTime {Ξ : Type*} (F : ℕ → ℕ → Set Ξ)
    (τ : Ξ → WithTop ℕ) (p : Ξ) : WithTop ℕ :=
  firstEventTime (fun t => ∃ s : ℕ, τ p = (s : WithTop ℕ) ∧ s < t ∧ p ∈ F s t)

theorem nextGoodTime_spec {Ξ : Type*} (G : ℕ → Set Ξ) (τ : Ξ → WithTop ℕ)
    (p : Ξ) {t : ℕ} (ht : nextGoodTime G τ p = t) :
    τ p < (t : WithTop ℕ) ∧ p ∈ G t := firstEventTime_spec _ ht

theorem le_nextGoodTime {Ξ : Type*} (G : ℕ → Set Ξ) (τ : Ξ → WithTop ℕ) (p : Ξ) :
    τ p ≤ nextGoodTime G τ p := by
  by_cases ht : nextGoodTime G τ p = ⊤
  · rw [ht]; exact le_top
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [← ht]
    exact (nextGoodTime_spec G τ p ht.symm).1.le

theorem firstDisagreementTime_spec {Ξ : Type*} (F : ℕ → ℕ → Set Ξ)
    (τ : Ξ → WithTop ℕ) (p : Ξ) {t : ℕ} (ht : firstDisagreementTime F τ p = t) :
    ∃ s : ℕ, τ p = (s : WithTop ℕ) ∧ s < t ∧ p ∈ F s t := firstEventTime_spec _ ht

theorem le_firstDisagreementTime {Ξ : Type*} (F : ℕ → ℕ → Set Ξ)
    (τ : Ξ → WithTop ℕ) (p : Ξ) : τ p ≤ firstDisagreementTime F τ p := by
  by_cases ht : firstDisagreementTime F τ p = ⊤
  · rw [ht]; exact le_top
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ht
    obtain ⟨s, hs, hst, _⟩ := firstDisagreementTime_spec F τ p ht.symm
    rw [← ht, hs]
    exact WithTop.coe_le_coe.mpr hst.le

theorem firstDisagreementTime_le_of_mem {Ξ : Type*} (F : ℕ → ℕ → Set Ξ)
    (τ : Ξ → WithTop ℕ) (p : Ξ) {s t : ℕ} (hs : τ p = s) (hst : s < t)
    (hf : p ∈ F s t) : firstDisagreementTime F τ p ≤ t :=
  firstEventTime_le_of_mem _ ⟨s, hs, hst, hf⟩

theorem isStoppingTime_nextGoodTime {Ξ : Type*} [m : MeasurableSpace Ξ]
    (f : Filtration ℕ m) (G : ℕ → Set Ξ)
    (hG : ∀ t, MeasurableSet[f t] (G t)) (τ : Ξ → WithTop ℕ) (hτ : IsStoppingTime f τ) :
    IsStoppingTime f (nextGoodTime G τ) := by
  apply isStoppingTime_firstEventTime
  intro t
  exact (hτ.measurableSet_lt t).inter (hG t)

theorem isStoppingTime_firstDisagreementTime {Ξ : Type*} [m : MeasurableSpace Ξ]
    (f : Filtration ℕ m) (F : ℕ → ℕ → Set Ξ)
    (hF : ∀ s t, s < t → MeasurableSet[f t] (F s t))
    (τ : Ξ → WithTop ℕ) (hτ : IsStoppingTime f τ) :
    IsStoppingTime f (firstDisagreementTime F τ) := by
  apply isStoppingTime_firstEventTime
  intro t
  let : MeasurableSpace Ξ := f t
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  by_cases hs : s < t
  · simp only [hs, true_and]
    exact (f.mono hs.le _ (hτ.measurableSet_eq s)).inter (hF s t hs)
  · simp only [hs, false_and, and_false, ofPred_false]
    exact MeasurableSet.empty

def couplingAttemptTime {Ξ : Type*} (G : ℕ → Set Ξ) (F : ℕ → ℕ → Set Ξ)
    (start : Ξ → WithTop ℕ) : ℕ → Ξ → WithTop ℕ
  | 0 => nextGoodTime G start
  | i + 1 => nextGoodTime G (firstDisagreementTime F (couplingAttemptTime G F start i))

theorem couplingAttemptTime_good {Ξ : Type*} (G : ℕ → Set Ξ) (F : ℕ → ℕ → Set Ξ)
    (start : Ξ → WithTop ℕ) (i : ℕ) (p : Ξ) {t : ℕ}
    (ht : couplingAttemptTime G F start i p = t) : p ∈ G t := by
  cases i with
  | zero => exact (nextGoodTime_spec G start p ht).2
  | succ i => exact (nextGoodTime_spec G _ p ht).2

theorem couplingAttemptTime_mono {Ξ : Type*} (G : ℕ → Set Ξ) (F : ℕ → ℕ → Set Ξ)
    (start : Ξ → WithTop ℕ) (p : Ξ) : Monotone (fun i => couplingAttemptTime G F start i p) := by
  apply monotone_nat_of_le_succ
  intro i
  exact (le_firstDisagreementTime F _ p).trans (le_nextGoodTime G _ p)

theorem couplingAttemptTime_disagreement_le {Ξ : Type*} (G : ℕ → Set Ξ)
    (F : ℕ → ℕ → Set Ξ) (start : Ξ → WithTop ℕ) (p : Ξ) {i j : ℕ} (hij : i < j) :
    firstDisagreementTime F (couplingAttemptTime G F start i) p ≤
      couplingAttemptTime G F start j p := by
  exact (show firstDisagreementTime F (couplingAttemptTime G F start i) p ≤
      couplingAttemptTime G F start (i + 1) p from le_nextGoodTime G _ p).trans
    (couplingAttemptTime_mono G F start p (Nat.succ_le_of_lt hij))

theorem couplingAttemptTime_failure_witness {Ξ : Type*} (G : ℕ → Set Ξ)
    (F : ℕ → ℕ → Set Ξ) (start : Ξ → WithTop ℕ) (p : Ξ) {i j s t : ℕ}
    (hij : i < j) (hs : couplingAttemptTime G F start i p = s)
    (ht : couplingAttemptTime G F start j p = t) :
    ∃ u : ℕ, s < u ∧ u ≤ t ∧ p ∈ F s u ∧
      ∀ v : ℕ, s < v → p ∈ F s v → u ≤ v := by
  have hle := couplingAttemptTime_disagreement_le G F start p hij
  rw [ht] at hle
  have hfinite : firstDisagreementTime F (couplingAttemptTime G F start i) p ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top) hle
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfinite
  obtain ⟨s', hs', hsu, hf⟩ := firstDisagreementTime_spec F _ p hu.symm
  have heq : s' = s := WithTop.coe_injective (hs'.symm.trans hs)
  subst s'
  refine ⟨u, hsu, ?_, hf, ?_⟩
  · rw [← hu] at hle
    exact WithTop.coe_le_coe.mp hle
  · intro v hsv hv
    have hv' := firstDisagreementTime_le_of_mem F _ p hs hsv hv
    rw [← hu] at hv'
    exact WithTop.coe_le_coe.mp hv'

theorem isStoppingTime_couplingAttemptTime {Ξ : Type*} [m : MeasurableSpace Ξ]
    (f : Filtration ℕ m) (G : ℕ → Set Ξ) (F : ℕ → ℕ → Set Ξ)
    (hG : ∀ t, MeasurableSet[f t] (G t))
    (hF : ∀ s t, s < t → MeasurableSet[f t] (F s t))
    (start : Ξ → WithTop ℕ) (hstart : IsStoppingTime f start) (i : ℕ) :
    IsStoppingTime f (couplingAttemptTime G F start i) := by
  induction i with
  | zero => exact isStoppingTime_nextGoodTime f G hG start hstart
  | succ i ih =>
      exact isStoppingTime_nextGoodTime f G hG _
        (isStoppingTime_firstDisagreementTime f F hF _ ih)

end Capacity
