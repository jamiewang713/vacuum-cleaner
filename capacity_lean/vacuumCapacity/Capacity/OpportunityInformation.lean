import Capacity.EscapeOpportunity
import Mathlib.MeasureTheory.Group.Arithmetic

/-! The event needed for opportunity counting only uses the occupation horizon. Local
exclusion makes its outcome determined by the next sufficiently separated local origin,
even when that origin occurs before the nominal end of the window. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace Capacity

def countingSuccess {X : Type*} (W : ℕ → X) (G E : Set X) (gap H m s : ℕ) : Prop :=
  (∀ n : ℕ, s + gap ≤ n → n ≤ s + H → W n ∉ G) ∧
    m ≤ (occupationBlock W E H s).card

theorem keptOpportunities_congr_before (active active' : ℕ → Prop) (gap N : ℕ)
    (h : ∀ n < N, active n ↔ active' n) :
    keptOpportunities active gap N = keptOpportunities active' gap N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hprev := ih (fun n hn => h n (by omega))
      rw [keptOpportunities_succ, keptOpportunities_succ, hprev, h N (by omega)]

theorem occupationBlock_congr_prefix {X : Type*} {W V : ℕ → X} (E : Set X) (H s : ℕ)
    (h : ∀ n ≤ s + H, W n = V n) : occupationBlock W E H s = occupationBlock V E H s := by
  unfold occupationBlock
  apply Finset.filter_congr
  intro n hn
  rw [h n (Finset.mem_Ioc.mp hn).2]

theorem countingSuccess_congr_prefix {X : Type*} {W V : ℕ → X} (G E : Set X)
    (gap H m s : ℕ) (h : ∀ n ≤ s + H, W n = V n) :
    countingSuccess W G E gap H m s ↔ countingSuccess V G E gap H m s := by
  have hblock := occupationBlock_congr_prefix E H s h
  constructor
  · rintro ⟨hno, hmass⟩
    refine ⟨?_, by simpa only [← hblock] using hmass⟩
    intro n hlo hhi
    rw [← h n hhi]
    exact hno n hlo hhi
  · rintro ⟨hno, hmass⟩
    refine ⟨?_, by simpa only [hblock] using hmass⟩
    intro n hlo hhi
    rw [h n hhi]
    exact hno n hlo hhi

/-- If the next local origin is inside the old window, success is already ruled out.
Otherwise the whole window has been observed. No stopping-time assumption is used here. -/
theorem countingSuccess_congr_until_next_origin {X : Type*} {W V : ℕ → X}
    (G E : Set X) (gap H m s t : ℕ) (hgap : s + gap ≤ t) (hnext : W t ∈ G)
    (h : ∀ n ≤ t, W n = V n) :
    countingSuccess W G E gap H m s ↔ countingSuccess V G E gap H m s := by
  by_cases hH : s + H ≤ t
  · exact countingSuccess_congr_prefix G E gap H m s (fun n hn => h n (hn.trans hH))
  · have hle : t ≤ s + H := by omega
    have hnextV : V t ∈ G := by rw [← h t le_rfl]; exact hnext
    exact ⟨fun hs => False.elim (hs.1 t hgap hle hnext),
      fun hs => False.elim (hs.1 t hgap hle hnextV)⟩

theorem countingSuccess_truncate_at_next_origin {X : Type*} (W : ℕ → X)
    (G E : Set X) (gap H m s t : ℕ) (hgap : s + gap ≤ t) (hnext : W t ∈ G) :
    countingSuccess W G E gap H m s ↔
      countingSuccess (fun n => W (min n t)) G E gap H m s :=
  countingSuccess_congr_until_next_origin G E gap H m s t hgap hnext
    (fun n hn => by simp only [min_eq_left hn])

theorem measurable_occupationBlock_card {X : Type*} [MeasurableSpace X]
    {E : Set X} (hE : MeasurableSet E) (H s : ℕ) :
    Measurable (fun W : ℕ → X => (occupationBlock W E H s).card) := by
  simp only [occupationBlock, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.measurable_sum _ (fun n _ =>
    Measurable.ite (hE.preimage (measurable_pi_apply n)) measurable_const measurable_const)

theorem measurableSet_countingSuccess {X : Type*} [MeasurableSpace X]
    {G E : Set X} (hG : MeasurableSet G) (hE : MeasurableSet E) (gap H m s : ℕ) :
    MeasurableSet {W : ℕ → X | countingSuccess W G E gap H m s} := by
  simp only [countingSuccess, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter (fun _ : s + gap ≤ n =>
    MeasurableSet.iInter (fun _ : n ≤ s + H => (hG.preimage (measurable_pi_apply n)).compl)))).inter
      (measurableSet_le measurable_const (measurable_occupationBlock_card hE H s))

namespace Parameters

theorem escapeEvent_implies_countingSuccess {d : ℕ} (p : Parameters d) (W : Path d)
    {s : ℕ} {E : Set (Space d)} (hR : 2 ≤ p.R ^ 2)
    (hesc : (fun n => W (s + n)) ∈ p.escapeEvent E) :
    countingSuccess W p.enlargedBall (Metric.ball 0 ((1 - 3 / (d : ℝ)) * p.R))
      ⌈40 * p.r ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊ s :=
  ⟨fun _ hlo hhi => p.escapeEvent_no_return_at_opportunity W hesc hlo hhi,
    p.escapeEvent_occupation_lower_bound W hR hesc⟩

theorem countingSuccesses_log_bound {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    (W : Path d) (S : Finset ℕ) {τ : ℕ}
    (hτ : 0 < τ) (hstop : (τ : ℕ∞) ≤ shallowSpendingTime p.R W)
    (hstart : ∀ s ∈ S, s < τ ∧ W s ∈ p.enlargedBall)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s < t → s + ⌈40 * p.r ^ 2⌉₊ ≤ t)
    (hsucc : ∀ s ∈ S,
      countingSuccess W p.enlargedBall (Metric.ball 0 ((1 - 3 / (d : ℝ)) * p.R))
        ⌈40 * p.r ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊ s) :
    (S.card : ℝ) < 2 * Real.log p.R ^ 3 + 1 := by
  have hR4 := (p.admissible_scale_bounds hp).2.2.2
  have hR0 : 0 ≤ p.R := by unfold R; positivity
  have hR1 : 1 ≤ p.R := by nlinarith
  exact successful_opportunities_log_bound p.R W p.enlargedBall S hR1 hτ hstop
    (Nat.le_ceil _) hstart hsep (fun s hs => (hsucc s hs).1) (fun s hs => (hsucc s hs).2)

end Parameters
end Capacity
