import Capacity.CouplingAttemptTimes
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

/-! Window density supplies joint opportunities and bounds the waiting part
of the first-disagreement retry schedule. These are deterministic implications;
no relaxed-time density estimate is assumed to have been proved. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace Capacity

def HasGoodWindows {Ξ : Type*} (G : ℕ → Set Ξ) (L T : ℕ) (p : Ξ) : Prop :=
  ∀ s ≤ T, ∃ t : ℕ, s < t ∧ t ≤ s + L ∧ p ∈ G t

theorem hasGoodWindows_inter_of_card {Ξ : Type*} (G₁ G₂ : ℕ → Set Ξ)
    (L T : ℕ) (p : Ξ)
    (hcard : ∀ s ≤ T, L <
      ((Finset.Ioc s (s + L)).filter (fun t => p ∈ G₁ t)).card +
      ((Finset.Ioc s (s + L)).filter (fun t => p ∈ G₂ t)).card) :
    HasGoodWindows (fun t => G₁ t ∩ G₂ t) L T p := by
  intro s hs
  have hc := hcard s hs
  have hi := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.filter_subset (fun t => p ∈ G₁ t) (Finset.Ioc s (s + L)))
    (Finset.filter_subset (fun t => p ∈ G₂ t) (Finset.Ioc s (s + L)))
    (show (Finset.Ioc s (s + L)).card < _ from by simpa using hc)
  obtain ⟨t, ht⟩ := hi
  obtain ⟨ht₁, ht₂⟩ := Finset.mem_inter.mp ht
  obtain ⟨hts, h₁⟩ := Finset.mem_filter.mp ht₁
  obtain ⟨_, h₂⟩ := Finset.mem_filter.mp ht₂
  exact ⟨t, (Finset.mem_Ioc.mp hts).1, (Finset.mem_Ioc.mp hts).2, h₁, h₂⟩

theorem hasGoodWindows_inter_of_majorities {Ξ : Type*} (G₁ G₂ : ℕ → Set Ξ)
    (L T : ℕ) (p : Ξ)
    (h₁ : ∀ s ≤ T, L < 2 * ((Finset.Ioc s (s + L)).filter (fun t => p ∈ G₁ t)).card)
    (h₂ : ∀ s ≤ T, L < 2 * ((Finset.Ioc s (s + L)).filter (fun t => p ∈ G₂ t)).card) :
    HasGoodWindows (fun t => G₁ t ∩ G₂ t) L T p := by
  apply hasGoodWindows_inter_of_card G₁ G₂ L T p
  intro s hs
  have := h₁ s hs
  have := h₂ s hs
  omega

theorem nextGoodTime_le_of_window {Ξ : Type*} (G : ℕ → Set Ξ)
    (τ : Ξ → WithTop ℕ) (p : Ξ) {s L : ℕ} (hτ : τ p = s)
    (hwin : ∃ t : ℕ, s < t ∧ t ≤ s + L ∧ p ∈ G t) :
    nextGoodTime G τ p ≤ (s + L : ℕ) := by
  obtain ⟨t, hst, htL, ht⟩ := hwin
  apply (firstEventTime_le_iff _ _).mpr
  refine ⟨t, htL, ?_, ht⟩
  rw [hτ]
  exact WithTop.coe_lt_coe.mpr hst

theorem couplingAttemptTime_initial_gap {Ξ : Type*} (G : ℕ → Set Ξ)
    (F : ℕ → ℕ → Set Ξ) (start : Ξ → WithTop ℕ) (p : Ξ) {s L T : ℕ}
    (hstart : start p = s) (hsT : s ≤ T) (hwin : HasGoodWindows G L T p) :
    couplingAttemptTime G F start 0 p ≤ (s + L : ℕ) :=
  nextGoodTime_le_of_window G start p hstart (hwin s hsT)

theorem couplingAttemptTime_next_gap {Ξ : Type*} (G : ℕ → Set Ξ)
    (F : ℕ → ℕ → Set Ξ) (start : Ξ → WithTop ℕ) (p : Ξ) {s L T : ℕ}
    (i : ℕ) (hs : firstDisagreementTime F (couplingAttemptTime G F start i) p = s)
    (hsT : s ≤ T) (hwin : HasGoodWindows G L T p) :
    couplingAttemptTime G F start (i + 1) p ≤ (s + L : ℕ) :=
  nextGoodTime_le_of_window G _ p hs (hwin s hsT)

theorem couplingAttemptTime_terminal_gap {Ξ : Type*} (G : ℕ → Set Ξ)
    (F : ℕ → ℕ → Set Ξ) (start : Ξ → WithTop ℕ) (p : Ξ) {s L T : ℕ}
    (i : ℕ) (hs : firstDisagreementTime F (couplingAttemptTime G F start i) p = s)
    (hsT : s ≤ T) (hwin : HasGoodWindows G L T p)
    (hnext : (T : WithTop ℕ) < couplingAttemptTime G F start (i + 1) p) : T < s + L := by
  exact WithTop.coe_lt_coe.mp (hnext.trans_le
    (couplingAttemptTime_next_gap G F start p i hs hsT hwin))

end Capacity
