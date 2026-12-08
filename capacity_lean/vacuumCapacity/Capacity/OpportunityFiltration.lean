import Capacity.OpportunityInformation
import Mathlib.Probability.Process.Stopping

/-! The success event used for counting is known at the next separated local origin.
These are filtration statements for any adapted path. They supply no lower bound on the
conditional success probability of the Poisson cleaner. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace Capacity

theorem measurable_keptOpportunities {Ω : Type*} [MeasurableSpace Ω]
    (active : Ω → ℕ → Prop) (gap N : ℕ)
    (hactive : ∀ n < N, MeasurableSet {ω | active ω n}) :
    Measurable (fun ω => keptOpportunities (active ω) gap N) := by
  classical
  induction N with
  | zero => simpa only [keptOpportunities_zero] using
      (measurable_const : Measurable (fun _ : Ω => (∅ : Finset ℕ)))
  | succ N ih =>
      have hprev := ih (fun n hn => hactive n (by omega))
      have hcheck : MeasurableSet {ω | active ω N ∧
          ∀ s ∈ keptOpportunities (active ω) gap N, s + gap ≤ N} :=
        (hactive N (by omega)).inter (measurableSet_setOfPred.mpr
          ((measurable_of_countable (fun S : Finset ℕ => ∀ s ∈ S, s + gap ≤ N)).comp hprev))
      simp only [keptOpportunities_succ]
      exact Measurable.ite hcheck
        ((measurable_of_countable (fun S : Finset ℕ => insert N S)).comp hprev) hprev

theorem measurable_keptOpportunities_at {Ω : Type*} [MeasurableSpace Ω]
    (f : Filtration ℕ ‹MeasurableSpace Ω›) (active : Ω → ℕ → Prop)
    (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n}) (gap n : ℕ) :
    Measurable[f n] (fun ω => keptOpportunities (active ω) gap (n + 1)) := by
  let : MeasurableSpace Ω := f n
  exact measurable_keptOpportunities active gap (n + 1)
    (fun s hs => f.mono (by omega) _ (hactive s))

theorem measurableSet_selectedOpportunity {Ω : Type*} [MeasurableSpace Ω]
    (f : Filtration ℕ ‹MeasurableSpace Ω›) (active : Ω → ℕ → Prop)
    (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n}) (gap n : ℕ) :
    MeasurableSet[f n] {ω | n ∈ keptOpportunities (active ω) gap (n + 1)} :=
  (measurableSet_mem_finset n).preimage (measurable_keptOpportunities_at f active hactive gap n)

theorem measurable_frozenPath {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (f : Filtration ℕ ‹MeasurableSpace Ω›) (W : Ω → ℕ → X)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n)) (t : ℕ) :
    Measurable[f t] (fun ω n => W ω (min n t)) := by
  let : MeasurableSpace Ω := f t
  exact measurable_pi_lambda _ (fun n =>
    (hW (min n t)).mono (f.mono (min_le_right n t)) le_rfl)

/-- On a local return at t, an earlier separated trial is either already complete or
already unsuccessful. Its outcome on this event is therefore observable at t. -/
theorem measurableSet_countingSuccess_inter_origin
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (f : Filtration ℕ ‹MeasurableSpace Ω›) (W : Ω → ℕ → X)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n))
    {G E : Set X} (hG : MeasurableSet G) (hE : MeasurableSet E)
    (gap H m s t : ℕ) (hgap : s + gap ≤ t) :
    MeasurableSet[f t] {ω | countingSuccess (W ω) G E gap H m s ∧ W ω t ∈ G} := by
  have heq : {ω | countingSuccess (W ω) G E gap H m s ∧ W ω t ∈ G} =
      {ω | countingSuccess (fun n => W ω (min n t)) G E gap H m s} ∩
        {ω | W ω t ∈ G} := by
    ext ω
    constructor
    · rintro ⟨hs, ht⟩
      exact ⟨(countingSuccess_truncate_at_next_origin (W ω) G E gap H m s t hgap ht).mp hs, ht⟩
    · rintro ⟨hs, ht⟩
      exact ⟨(countingSuccess_truncate_at_next_origin (W ω) G E gap H m s t hgap ht).mpr hs, ht⟩
  rw [heq]
  exact ((measurableSet_countingSuccess hG hE gap H m s).preimage
    (measurable_frozenPath f W hW t)).inter (hG.preimage (hW t))

/-- The same observation rule applies to any prefix-selected earlier time. The fibre
condition is the discrete information requirement, not a stochastic estimate. -/
theorem measurableSet_selected_countingSuccess_inter_origin
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (f : Filtration ℕ ‹MeasurableSpace Ω›) (W : Ω → ℕ → X)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n))
    {G E : Set X} (hG : MeasurableSet G) (hE : MeasurableSet E)
    (gap H m t : ℕ) (σ : Ω → ℕ)
    (hσ : ∀ s, MeasurableSet[f s] {ω | σ ω = s}) :
    MeasurableSet[f t] {ω | σ ω + gap ≤ t ∧ W ω t ∈ G ∧
      countingSuccess (W ω) G E gap H m (σ ω)} := by
  have heq : {ω | σ ω + gap ≤ t ∧ W ω t ∈ G ∧
      countingSuccess (W ω) G E gap H m (σ ω)} =
      ⋃ s : ℕ, ⋃ (_ : s + gap ≤ t),
        {ω | σ ω = s} ∩ {ω | countingSuccess (W ω) G E gap H m s ∧ W ω t ∈ G} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsep, hlocal, hsuccess⟩
      exact ⟨σ ω, hsep, rfl, hsuccess, hlocal⟩
    · rintro ⟨s, hsep, hσs, hsuccess, hlocal⟩
      subst s
      exact ⟨hsep, hlocal, hsuccess⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iUnion
  intro hsep
  have hσt : MeasurableSet[f t] {ω | σ ω = s} := f.mono (by omega) _ (hσ s)
  exact hσt.inter
    (measurableSet_countingSuccess_inter_origin f W hW hG hE gap H m s t hsep)

/-- A trial selected from the revealed prefix has a measurable outcome at a later
finite local stopping time. The long-window success need not itself be a stopping event. -/
theorem measurableSet_countingSuccess_at_next_stoppingTime
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (f : Filtration ℕ ‹MeasurableSpace Ω›) (W : Ω → ℕ → X)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n))
    {G E : Set X} (hG : MeasurableSet G) (hE : MeasurableSet E)
    (gap H m : ℕ) (σ τ : Ω → ℕ)
    (hσ : ∀ s, MeasurableSet[f s] {ω | σ ω = s})
    (hτ : IsStoppingTime f (fun ω => (τ ω : WithTop ℕ)))
    (hgap : ∀ ω, σ ω + gap ≤ τ ω) (hnext : ∀ ω, W ω (τ ω) ∈ G) :
    MeasurableSet[hτ.measurableSpace]
      {ω | countingSuccess (W ω) G E gap H m (σ ω)} := by
  let B := {ω | countingSuccess (W ω) G E gap H m (σ ω)}
  have hfiber (t : ℕ) : MeasurableSet[f t] (B ∩ {ω | (τ ω : WithTop ℕ) = t}) := by
    have heq : B ∩ {ω | (τ ω : WithTop ℕ) = t} =
        {ω | σ ω + gap ≤ t ∧ W ω t ∈ G ∧
          countingSuccess (W ω) G E gap H m (σ ω)} ∩
          {ω | (τ ω : WithTop ℕ) = t} := by
      ext ω
      constructor
      · rintro ⟨hB, ht⟩
        have hτt : τ ω = t := by exact_mod_cast ht
        exact ⟨⟨by simpa only [hτt] using hgap ω,
          by simpa only [hτt] using hnext ω, hB⟩, ht⟩
      · rintro ⟨⟨_, _, hB⟩, ht⟩
        exact ⟨hB, ht⟩
    rw [heq]
    exact (measurableSet_selected_countingSuccess_inter_origin f W hW hG hE gap H m t σ hσ).inter
      (hτ.measurableSet_eq t)
  have heq : B = ⋃ t : ℕ, B ∩ {ω | (τ ω : WithTop ℕ) = t} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hB => ⟨τ ω, hB, rfl⟩, fun ⟨_, hB, _⟩ => hB⟩
  change MeasurableSet[hτ.measurableSpace] B
  rw [heq]
  exact MeasurableSet.iUnion (fun t => (hτ.measurableSet_inter_eq_iff B t).mpr (hfiber t))

end Capacity
