import Capacity.H2Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Deterministic opportunity selection and occupation counting. A successful opportunity
must exclude later opportunity origins over its long time window. This property is an
explicit intermediate proof obligation, not an additional stochastic model assumption. -/

noncomputable section

open Set
open scoped BigOperators ENNReal Classical

namespace Capacity

open scoped Classical in
def keptOpportunities (active : ℕ → Prop) (gap : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
      if active n ∧ ∀ s ∈ keptOpportunities active gap n, s + gap ≤ n then
        insert n (keptOpportunities active gap n)
      else keptOpportunities active gap n

@[simp] theorem keptOpportunities_zero (active : ℕ → Prop) (gap : ℕ) :
    keptOpportunities active gap 0 = ∅ := rfl

open scoped Classical in
theorem keptOpportunities_succ (active : ℕ → Prop) (gap n : ℕ) :
    keptOpportunities active gap (n + 1) =
      if active n ∧ ∀ s ∈ keptOpportunities active gap n, s + gap ≤ n then
        insert n (keptOpportunities active gap n)
      else keptOpportunities active gap n := rfl

/-- The forward greedy selection uses only activity at the current and earlier times. -/
theorem keptOpportunities_spec (active : ℕ → Prop) {gap : ℕ} (hgap : 0 < gap) (N : ℕ) :
    (∀ s ∈ keptOpportunities active gap N, s < N ∧ active s) ∧
    (∀ s ∈ keptOpportunities active gap N, ∀ t ∈ keptOpportunities active gap N,
      s < t → s + gap ≤ t) ∧
    (∀ t < N, active t → ∃ s ∈ keptOpportunities active gap N, s ≤ t ∧ t < s + gap) := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
      rw [keptOpportunities_succ]
      split_ifs with h
      · refine ⟨?_, ?_, ?_⟩
        · intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact ⟨by omega, h.1⟩
          · exact ⟨by have := (ih.1 s hs).1; omega, (ih.1 s hs).2⟩
        · intro s hs t ht hst
          rcases Finset.mem_insert.mp hs with rfl | hs
          · rcases Finset.mem_insert.mp ht with rfl | ht
            · omega
            · have := (ih.1 t ht).1; omega
          · rcases Finset.mem_insert.mp ht with rfl | ht
            · exact h.2 s hs
            · exact ih.2.1 s hs t ht hst
        · intro t ht ha
          by_cases htN : t = N
          · subst t
            exact ⟨N, Finset.mem_insert_self _ _, le_rfl, by omega⟩
          · obtain ⟨s, hs, hst, hts⟩ := ih.2.2 t (by omega) ha
            exact ⟨s, Finset.mem_insert_of_mem hs, hst, hts⟩
      · refine ⟨?_, ih.2.1, ?_⟩
        · intro s hs
          exact ⟨by have := (ih.1 s hs).1; omega, (ih.1 s hs).2⟩
        · intro t ht ha
          by_cases htN : t = N
          · subst t
            have hnot : ¬ ∀ s ∈ keptOpportunities active gap N, s + gap ≤ N :=
              fun hh => h ⟨ha, hh⟩
            push Not at hnot
            obtain ⟨s, hs, hNs⟩ := hnot
            exact ⟨s, hs, (ih.1 s hs).1.le, hNs⟩
          · exact ih.2.2 t (by omega) ha

theorem active_count_le_gap_mul_kept (active : ℕ → Prop) {gap : ℕ} (hgap : 0 < gap) (N : ℕ) :
    ((Finset.range N).filter active).card ≤ gap * (keptOpportunities active gap N).card := by
  classical
  have hcover : (Finset.range N).filter active ⊆
      (keptOpportunities active gap N).biUnion (fun s => Finset.Ico s (s + gap)) := by
    intro t ht
    obtain ⟨s, hs, hlo, hhi⟩ := (keptOpportunities_spec active hgap N).2.2 t
      (Finset.mem_range.mp (Finset.mem_filter.mp ht).1) (Finset.mem_filter.mp ht).2
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_Ico.mpr ⟨hlo, hhi⟩⟩
  calc
    _ ≤ ((keptOpportunities active gap N).biUnion (fun s => Finset.Ico s (s + gap))).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ s ∈ keptOpportunities active gap N, (Finset.Ico s (s + gap)).card :=
      Finset.card_biUnion_le
    _ = _ := by simp [Nat.mul_comm]

def occupationBefore {X : Type*} (W : ℕ → X) (E : Set X) (τ : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range τ).filter (fun n => W n ∈ E)

def occupationBlock {X : Type*} (W : ℕ → X) (E : Set X) (H s : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc s (s + H)).filter (fun n => W n ∈ E)

theorem success_horizon_lt_next_origin {X : Type*} (W : ℕ → X) (G : Set X)
    {s t gap H : ℕ} (hsep : s + gap ≤ t) (horigin : W t ∈ G)
    (hno : ∀ n : ℕ, s + gap ≤ n → n ≤ s + H → W n ∉ G) : s + H < t := by
  by_contra h
  exact hno t hsep (le_of_not_gt h) horigin

theorem occupationBlocks_disjoint {X : Type*} (W : ℕ → X) (E : Set X)
    {H s t : ℕ} (hsep : s + H < t) :
    Disjoint (occupationBlock W E H s) (occupationBlock W E H t) := by
  classical
  apply Finset.disjoint_left.mpr
  intro n hns hnt
  have hs := Finset.mem_Ioc.mp (Finset.mem_filter.mp hns).1
  have ht := Finset.mem_Ioc.mp (Finset.mem_filter.mp hnt).1
  omega

/-- Pairwise separated full windows can have at most one member crossing the cutoff. -/
theorem successful_occupation_count_le {X : Type*} (W : ℕ → X) (E : Set X)
    (S : Finset ℕ) {H τ m : ℕ}
    (hstart : ∀ s ∈ S, s < τ)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s < t → s + H < t)
    (hoccup : ∀ s ∈ S, m ≤ (occupationBlock W E H s).card) :
    m * S.card ≤ (occupationBefore W E τ).card + m := by
  classical
  let full := S.filter (fun s => s + H < τ)
  let terminal := S.filter (fun s => ¬ s + H < τ)
  have hterminal : terminal.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    have hsS := (Finset.mem_filter.mp hs).1
    have htS := (Finset.mem_filter.mp ht).1
    have hsτ := (Finset.mem_filter.mp hs).2
    have htτ := (Finset.mem_filter.mp ht).2
    rcases lt_trichotomy s t with hst | heq | hts
    · have := hsep s hsS t htS hst
      have := hstart t htS
      omega
    · exact heq
    · have := hsep t htS s hsS hts
      have := hstart s hsS
      omega
  have hdisj : (full : Set ℕ).PairwiseDisjoint (occupationBlock W E H) := by
    intro s hs t ht hst
    have hsS := (Finset.mem_filter.mp hs).1
    have htS := (Finset.mem_filter.mp ht).1
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · exact occupationBlocks_disjoint W E (hsep s hsS t htS hlt)
    · exact (occupationBlocks_disjoint W E (hsep t htS s hsS hgt)).symm
  have hsubset : full.biUnion (occupationBlock W E H) ⊆ occupationBefore W E τ := by
    intro n hn
    obtain ⟨s, hs, hns⟩ := Finset.mem_biUnion.mp hn
    have hsτ := (Finset.mem_filter.mp hs).2
    have hnrange := Finset.mem_Ioc.mp (Finset.mem_filter.mp hns).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hns).2⟩
  have hfull : m * full.card ≤ (occupationBefore W E τ).card := by
    calc
      _ = ∑ s ∈ full, m := by simp [Nat.mul_comm]
      _ ≤ ∑ s ∈ full, (occupationBlock W E H s).card :=
        Finset.sum_le_sum (fun s hs => hoccup s (Finset.mem_filter.mp hs).1)
      _ = (full.biUnion (occupationBlock W E H)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card hsubset
  have hcard : full.card + terminal.card = S.card := Finset.card_filter_add_card_filter_not _
  calc
    _ = m * full.card + m * terminal.card := by rw [← hcard, Nat.mul_add]
    _ ≤ (occupationBefore W E τ).card + m * 1 :=
      Nat.add_le_add hfull (Nat.mul_le_mul_left m hterminal)
    _ = _ := by simp

theorem successful_opportunities_count_le {X : Type*} (W : ℕ → X) (G E : Set X)
    (S : Finset ℕ) {gap H τ m : ℕ}
    (hstart : ∀ s ∈ S, s < τ ∧ W s ∈ G)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s < t → s + gap ≤ t)
    (hno : ∀ s ∈ S, ∀ n : ℕ, s + gap ≤ n → n ≤ s + H → W n ∉ G)
    (hoccup : ∀ s ∈ S, m ≤ (occupationBlock W E H s).card) :
    m * S.card ≤ (occupationBefore W E τ).card + m := by
  apply successful_occupation_count_le W E S (fun s hs => (hstart s hs).1) _ hoccup
  intro s hs t ht hst
  exact success_horizon_lt_next_origin W G (hsep s hs t ht hst) (hstart t ht).2 (hno s hs)

theorem shallowSpendingCount_lt_of_before_spending {d : ℕ} (R : ℝ) (W : Path d) (n : ℕ)
    (hn : (n : ℕ∞) < shallowSpendingTime R W) :
    (shallowSpendingCount R W n : ℝ) < R ^ 2 * Real.log R ^ 3 := by
  by_contra h
  exact (not_le_of_gt hn) (shallowSpendingTime_le_of_count (le_of_not_gt h))

theorem occupationBefore_lt_spending_level {d : ℕ} (R : ℝ) (W : Path d) {τ : ℕ}
    (hτ : 0 < τ) (hstop : (τ : ℕ∞) ≤ shallowSpendingTime R W) :
    ((occupationBefore W (Metric.ball 0 ((1 - 3 / (d : ℝ)) * R)) τ).card : ℝ) <
      R ^ 2 * Real.log R ^ 3 := by
  have hpre : ((τ - 1 : ℕ) : ℕ∞) < (τ : ℕ∞) := by
    exact_mod_cast (Nat.sub_lt hτ (by decide : 0 < 1))
  have h := shallowSpendingCount_lt_of_before_spending R W (τ - 1) (hpre.trans_le hstop)
  simpa only [shallowSpendingCount, occupationBefore, Nat.sub_add_cancel hτ] using h

/-- The clock pays for every successful full window except possibly the final one. -/
theorem successful_opportunities_before_spending {d : ℕ} (R : ℝ) (W : Path d)
    (G : Set (Space d)) (S : Finset ℕ) {gap H τ m : ℕ}
    (hτ : 0 < τ) (hstop : (τ : ℕ∞) ≤ shallowSpendingTime R W) (hm : 0 < m)
    (hstart : ∀ s ∈ S, s < τ ∧ W s ∈ G)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s < t → s + gap ≤ t)
    (hno : ∀ s ∈ S, ∀ n : ℕ, s + gap ≤ n → n ≤ s + H → W n ∉ G)
    (hoccup : ∀ s ∈ S,
      m ≤ (occupationBlock W (Metric.ball 0 ((1 - 3 / (d : ℝ)) * R)) H s).card) :
    (S.card : ℝ) < R ^ 2 * Real.log R ^ 3 / m + 1 := by
  have hcount := successful_opportunities_count_le W G
    (Metric.ball 0 ((1 - 3 / (d : ℝ)) * R)) S hstart hsep hno hoccup
  have hcountR : (m : ℝ) * S.card ≤
      (occupationBefore W (Metric.ball 0 ((1 - 3 / (d : ℝ)) * R)) τ).card + (m : ℝ) := by
    exact_mod_cast hcount
  have hclock := occupationBefore_lt_spending_level R W hτ hstop
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hstrict : (S.card : ℝ) * m < R ^ 2 * Real.log R ^ 3 + m := by nlinarith
  have h := (lt_div_iff₀ hmR).mpr hstrict
  simpa only [add_div, div_self hmR.ne'] using h

theorem successful_opportunities_log_bound {d : ℕ} (R : ℝ) (W : Path d)
    (G : Set (Space d)) (S : Finset ℕ) {gap H τ m : ℕ}
    (hR : 1 ≤ R) (hτ : 0 < τ) (hstop : (τ : ℕ∞) ≤ shallowSpendingTime R W)
    (hmass : R ^ 2 / 2 ≤ (m : ℝ))
    (hstart : ∀ s ∈ S, s < τ ∧ W s ∈ G)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s < t → s + gap ≤ t)
    (hno : ∀ s ∈ S, ∀ n : ℕ, s + gap ≤ n → n ≤ s + H → W n ∉ G)
    (hoccup : ∀ s ∈ S,
      m ≤ (occupationBlock W (Metric.ball 0 ((1 - 3 / (d : ℝ)) * R)) H s).card) :
    (S.card : ℝ) < 2 * Real.log R ^ 3 + 1 := by
  have hmR : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmass
  have hm : 0 < m := by exact_mod_cast hmR
  have hlog : 0 ≤ Real.log R ^ 3 := pow_nonneg (Real.log_nonneg hR) _
  have hfrac : R ^ 2 * Real.log R ^ 3 / m ≤ 2 * Real.log R ^ 3 := by
    apply (div_le_iff₀ hmR).mpr
    nlinarith [mul_le_mul_of_nonneg_right hmass hlog]
  exact (successful_opportunities_before_spending R W G S hτ hstop hm
    hstart hsep hno hoccup).trans_le (add_le_add hfrac le_rfl)

end Capacity
