import Capacity.OpportunityFiltration

/-! Enumeration of the forward greedy opportunities by stopping times. A missing
opportunity has time infinity; its existence is not assumed. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace Capacity

theorem keptOpportunities_mono (active : ℕ → Prop) (gap : ℕ) :
    Monotone (keptOpportunities active gap) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [keptOpportunities_succ]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact le_rfl

theorem keptOpportunities_card_succ_le (active : ℕ → Prop) (gap n : ℕ) :
    (keptOpportunities active gap (n + 1)).card ≤ (keptOpportunities active gap n).card + 1 := by
  rw [keptOpportunities_succ]
  split_ifs
  · exact Finset.card_insert_le _ _
  · omega

def selectedOpportunityTime (active : ℕ → Prop) (gap k : ℕ) : WithTop ℕ :=
  if h : ∃ n, k < (keptOpportunities active gap (n + 1)).card then (Nat.find h : ℕ)
  else ⊤

theorem selectedOpportunityTime_le_iff (active : ℕ → Prop) (gap k n : ℕ) :
    selectedOpportunityTime active gap k ≤ n ↔ k < (keptOpportunities active gap (n + 1)).card := by
  classical
  unfold selectedOpportunityTime
  split_ifs with h
  · constructor
    · intro hle
      have hn : Nat.find h ≤ n := by exact_mod_cast hle
      exact (Nat.find_spec h).trans_le (Finset.card_le_card
        (keptOpportunities_mono active gap (Nat.add_le_add_right hn 1)))
    · intro hn
      exact_mod_cast (Nat.find_min' h hn)
  · have hn : ¬ k < (keptOpportunities active gap (n + 1)).card := fun hn => h ⟨n, hn⟩
    simp [hn]

theorem selectedOpportunityTime_lt_iff (active : ℕ → Prop) (gap k n : ℕ) :
    selectedOpportunityTime active gap k < n ↔ k < (keptOpportunities active gap n).card := by
  cases n with
  | zero => simp
  | succ n =>
      rw [← selectedOpportunityTime_le_iff active gap k n]
      cases selectedOpportunityTime active gap k with
      | top => simp
      | coe a =>
          change (WithTop.some a < WithTop.some (n + 1) ↔ WithTop.some a ≤ WithTop.some n)
          rw [WithTop.coe_lt_coe, WithTop.coe_le_coe]
          omega

theorem selectedOpportunityTime_card_before (active : ℕ → Prop) (gap k s : ℕ)
    (hs : selectedOpportunityTime active gap k = s) :
    (keptOpportunities active gap s).card = k := by
  have hlow := (selectedOpportunityTime_le_iff active gap k s).mp hs.le
  have hnot : ¬ k < (keptOpportunities active gap s).card := by
    rw [← selectedOpportunityTime_lt_iff]
    simp only [hs, lt_self_iff_false, not_false_eq_true]
  have hstep := keptOpportunities_card_succ_le active gap s
  omega

theorem selectedOpportunityTime_mem (active : ℕ → Prop) (gap k s : ℕ)
    (hs : selectedOpportunityTime active gap k = s) : s ∈ keptOpportunities active gap (s + 1) := by
  have hlow := (selectedOpportunityTime_le_iff active gap k s).mp hs.le
  have hcard := selectedOpportunityTime_card_before active gap k s hs
  rw [keptOpportunities_succ] at hlow ⊢
  split_ifs at hlow ⊢ with h
  · exact Finset.mem_insert_self _ _
  · omega

theorem selectedOpportunityTime_mono (active : ℕ → Prop) (gap : ℕ) :
    Monotone (selectedOpportunityTime active gap) := by
  intro i j hij
  by_cases ht : selectedOpportunityTime active gap j = ⊤
  · rw [ht]; exact le_top
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [← hn]
    apply (selectedOpportunityTime_le_iff active gap i n).mpr
    have hj := (selectedOpportunityTime_le_iff active gap j n).mp (le_of_eq hn.symm)
    omega

theorem selectedOpportunityTime_separated (active : ℕ → Prop) {gap : ℕ} (hgap : 0 < gap)
    {i j s t : ℕ} (hij : i < j)
    (hs : selectedOpportunityTime active gap i = s)
    (ht : selectedOpportunityTime active gap j = t) : s + gap ≤ t := by
  have hst : s ≤ t := by
    have := selectedOpportunityTime_mono active gap hij.le
    rw [hs, ht] at this
    exact_mod_cast this
  have hne : s ≠ t := by
    intro heq
    subst t
    have hi := selectedOpportunityTime_card_before active gap i s hs
    have hj := selectedOpportunityTime_card_before active gap j s ht
    omega
  have hs' : s ∈ keptOpportunities active gap (t + 1) :=
    keptOpportunities_mono active gap (Nat.add_le_add_right hst 1)
      (selectedOpportunityTime_mem active gap i s hs)
  exact (keptOpportunities_spec active hgap (t + 1)).2.1 s hs' t
    (selectedOpportunityTime_mem active gap j t ht) (lt_of_le_of_ne hst hne)

theorem selectedOpportunityTime_active (active : ℕ → Prop) {gap : ℕ} (hgap : 0 < gap)
    {k s : ℕ} (hs : selectedOpportunityTime active gap k = s) : active s :=
  ((keptOpportunities_spec active hgap (s + 1)).1 s
    (selectedOpportunityTime_mem active gap k s hs)).2

theorem isStoppingTime_selectedOpportunityTime {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (f : Filtration ℕ m₀) (active : Ω → ℕ → Prop)
    (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n}) (gap k : ℕ) :
    IsStoppingTime f (fun ω => selectedOpportunityTime (active ω) gap k) := by
  intro n
  change MeasurableSet[f n] {ω | selectedOpportunityTime (active ω) gap k ≤ n}
  have heq : {ω | selectedOpportunityTime (active ω) gap k ≤ n} =
      {ω | k < (keptOpportunities (active ω) gap (n + 1)).card} := by
    ext ω
    exact selectedOpportunityTime_le_iff (active ω) gap k n
  rw [heq]
  have hcard : Measurable[f n] (fun ω => (keptOpportunities (active ω) gap (n + 1)).card) :=
    ((measurable_of_countable (fun S : Finset ℕ => S.card)).comp
      (measurable_keptOpportunities_at f active hactive gap n))
  exact measurableSet_lt measurable_const hcard

def selectedOpportunityFiltration {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (f : Filtration ℕ m₀) (active : Ω → ℕ → Prop)
    (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n}) (gap : ℕ) : Filtration ℕ m₀ where
  seq k := (isStoppingTime_selectedOpportunityTime f active hactive gap k).measurableSpace
  mono' := fun _ _ hij => IsStoppingTime.measurableSpace_mono _ _
    (fun ω => selectedOpportunityTime_mono (active ω) gap hij)
  le' k := (isStoppingTime_selectedOpportunityTime f active hactive gap k).measurableSpace_le

theorem measurableSet_selectedOpportunity_exists {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (f : Filtration ℕ m₀) (active : Ω → ℕ → Prop)
    (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n}) (gap k : ℕ) :
    MeasurableSet[selectedOpportunityFiltration f active hactive gap k]
      {ω | selectedOpportunityTime (active ω) gap k ≠ ⊤} :=
  ((measurableSet_singleton ⊤).preimage
    (isStoppingTime_selectedOpportunityTime f active hactive gap k).measurable).compl

end Capacity
