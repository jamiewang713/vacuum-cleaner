import Capacity.GreedyPathLaw

/-! Projection to the visits inside a Borel set. The value infinity denotes
an absent visit; the projected path then takes the cemetery value Sum.inl ().
History is sampled from the original search clock, never rebuilt from the
compressed path. In particular, exterior search balls are retained. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace Capacity

def nextInteriorVisit {d : ℕ} (D : Set (Space d)) (w : Path d) (a : ℕ) : ℕ∞ :=
  if h : ∃ n : ℕ, a ≤ n ∧ w n ∈ D then (Nat.find h : ℕ∞) else ⊤

theorem nextInteriorVisit_eq_nat_iff {d : ℕ} (D : Set (Space d)) (w : Path d)
    (a n : ℕ) :
    nextInteriorVisit D w a = (n : ℕ∞) ↔
      a ≤ n ∧ w n ∈ D ∧ ∀ m, a ≤ m → m < n → w m ∉ D := by
  by_cases h : ∃ m : ℕ, a ≤ m ∧ w m ∈ D
  · simp only [nextInteriorVisit, dif_pos h, Nat.cast_inj, Nat.find_eq_iff]
    constructor
    · rintro ⟨⟨han, hn⟩, hmin⟩
      exact ⟨han, hn, fun m ham hmn hm => hmin m hmn ⟨ham, hm⟩⟩
    · rintro ⟨han, hn, hmin⟩
      exact ⟨⟨han, hn⟩, fun m hmn hm => hmin m hm.1 hmn hm.2⟩
  · constructor
    · intro ht
      simp [nextInteriorVisit, h] at ht
    · intro hn
      exact False.elim (h ⟨n, hn.1, hn.2.1⟩)

theorem nextInteriorVisit_eq_top_iff {d : ℕ} (D : Set (Space d)) (w : Path d)
    (a : ℕ) : nextInteriorVisit D w a = ⊤ ↔ ∀ n, a ≤ n → w n ∉ D := by
  by_cases h : ∃ n : ℕ, a ≤ n ∧ w n ∈ D
  · have hnot : ¬(∀ n, a ≤ n → w n ∉ D) := by
      intro hall
      obtain ⟨n, han, hn⟩ := h
      exact hall n han hn
    simp [nextInteriorVisit, h, hnot]
  · have hall : ∀ n, a ≤ n → w n ∉ D := fun n han hn => h ⟨n, han, hn⟩
    exact ⟨fun _ => hall, fun _ => by simp [nextInteriorVisit, h]⟩

def interiorVisitTime {d : ℕ} (D : Set (Space d)) (w : Path d) : ℕ → ℕ∞
  | 0 => nextInteriorVisit D w 0
  | k + 1 => if interiorVisitTime D w k = ⊤ then ⊤
      else nextInteriorVisit D w ((interiorVisitTime D w k).toNat + 1)

theorem interiorVisitTime_mem {d : ℕ} {D : Set (Space d)} {w : Path d}
    {k n : ℕ} (h : interiorVisitTime D w k = (n : ℕ∞)) : w n ∈ D := by
  cases k with
  | zero => exact ((nextInteriorVisit_eq_nat_iff D w 0 n).mp h).2.1
  | succ k =>
      simp only [interiorVisitTime] at h
      split_ifs at h with ht
      · simp at h
      · exact ((nextInteriorVisit_eq_nat_iff D w _ n).mp h).2.1

theorem interiorVisitTime_succ_of_top {d : ℕ} (D : Set (Space d)) (w : Path d)
    {k : ℕ} (h : interiorVisitTime D w k = ⊤) :
    interiorVisitTime D w (k + 1) = ⊤ := by simp [interiorVisitTime, h]

theorem interiorVisitTime_succ_eq_nat_iff {d : ℕ} (D : Set (Space d)) (w : Path d)
    {k m : ℕ} (h : interiorVisitTime D w k = (m : ℕ∞)) (n : ℕ) :
    interiorVisitTime D w (k + 1) = (n : ℕ∞) ↔
      m < n ∧ w n ∈ D ∧ ∀ j, m < j → j < n → w j ∉ D := by
  simp only [interiorVisitTime, h, ENat.natCast_ne_top, if_false, ENat.toNat_natCast,
    nextInteriorVisit_eq_nat_iff, Nat.succ_le_iff]

/-- Sum.inl () is the cemetery value after the last interior visit. -/
def interiorProjection {d : ℕ} (D : Set (Space d)) (w : Path d) :
    ℕ → Unit ⊕ Space d := fun k =>
  if interiorVisitTime D w k = ⊤ then Sum.inl ()
  else Sum.inr (w (interiorVisitTime D w k).toNat)

/-- Sample the full original history at each interior visit. -/
def interiorObservation {d : ℕ} (D : Set (Space d)) (w : Path d)
    (history : ℕ → Set (Space d)) : ℕ → Unit ⊕ (Space d × Set (Space d)) := fun k =>
  if interiorVisitTime D w k = ⊤ then Sum.inl ()
  else Sum.inr (w (interiorVisitTime D w k).toNat,
    history (interiorVisitTime D w k).toNat)

theorem interiorProjection_of_visit {d : ℕ} (D : Set (Space d)) (w : Path d)
    {k n : ℕ} (h : interiorVisitTime D w k = (n : ℕ∞)) :
    interiorProjection D w k = Sum.inr (w n) := by
  simp [interiorProjection, h]

theorem interiorObservation_of_visit {d : ℕ} (D : Set (Space d)) (w : Path d)
    (history : ℕ → Set (Space d)) {k n : ℕ}
    (h : interiorVisitTime D w k = (n : ℕ∞)) :
    interiorObservation D w history k = Sum.inr (w n, history n) := by
  simp [interiorObservation, h]

theorem measurable_nextInteriorVisit {d : ℕ} {D : Set (Space d)}
    (hD : MeasurableSet D) (a : ℕ) : Measurable (fun w : Path d => nextInteriorVisit D w a) := by
  apply ENat.measurable_iff.mpr
  intro n
  change MeasurableSet {w : Path d | nextInteriorVisit D w a = (n : ℕ∞)}
  simp_rw [nextInteriorVisit_eq_nat_iff]
  by_cases han : a ≤ n
  · simp only [han, true_and]
    apply (hD.preimage (measurable_pi_apply n)).inter
    change MeasurableSet {w : Path d | ∀ m, a ≤ m → m < n → w m ∉ D}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun m => MeasurableSet.iInter (fun _ : a ≤ m =>
      MeasurableSet.iInter (fun _ : m < n => (hD.preimage (measurable_pi_apply m)).compl)))
  · simp only [han, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

theorem measurable_interiorVisitTime {d : ℕ} {D : Set (Space d)}
    (hD : MeasurableSet D) (k : ℕ) : Measurable (fun w : Path d => interiorVisitTime D w k) := by
  induction k with
  | zero => exact measurable_nextInteriorVisit hD 0
  | succ k ih =>
      have hg : Measurable (fun p : ℕ∞ × Path d =>
          if p.1 = ⊤ then (⊤ : ℕ∞) else nextInteriorVisit D p.2 (p.1.toNat + 1)) := by
        apply measurable_from_prod_countable_right
        intro n
        by_cases hn : n = ⊤
        · simp only [hn, if_true]
          exact measurable_const
        · simp only [hn, if_false]
          exact measurable_nextInteriorVisit hD _
      exact hg.comp (ih.prodMk measurable_id)

theorem measurable_interiorProjection {d : ℕ} {D : Set (Space d)}
    (hD : MeasurableSet D) : Measurable (interiorProjection D) := by
  apply measurable_pi_lambda
  intro k
  have hg : Measurable (fun p : ℕ∞ × Path d =>
      if p.1 = ⊤ then (Sum.inl () : Unit ⊕ Space d) else Sum.inr (p.2 p.1.toNat)) := by
    apply measurable_from_prod_countable_right
    intro n
    by_cases hn : n = ⊤
    · simp only [hn, if_true]
      exact measurable_const
    · simp only [hn, if_false]
      exact measurable_inr.comp (measurable_pi_apply n.toNat)
  exact hg.comp ((measurable_interiorVisitTime hD k).prodMk measurable_id)

end Capacity
