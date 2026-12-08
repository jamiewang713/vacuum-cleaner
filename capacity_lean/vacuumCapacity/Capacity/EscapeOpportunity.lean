import Capacity.OpportunityPacking
import Capacity.EscapeGeometry

/-! The original escape event supplies the local exclusion and occupation needed for
deterministic success counting. This does not prove that actual opportunities have the
conditional escape probability claimed in the access argument. -/

noncomputable section

open Set Metric
open scoped BigOperators ENNReal Classical

namespace Capacity

theorem late_window_card_ge_half {q : ℝ} (hq : 2 ≤ q) :
    ⌈q / 2⌉₊ ≤ (Finset.Icc ⌈q⌉₊ ⌊2 * q⌋₊).card := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ q by linarith)
  have hf := Nat.lt_floor_add_one (2 * q)
  have hle : ⌈q⌉₊ ≤ ⌊2 * q⌋₊ + 1 := by
    exact_mod_cast (show (⌈q⌉₊ : ℝ) ≤ (⌊2 * q⌋₊ : ℝ) + 1 by linarith)
  apply Nat.ceil_le.mpr
  rw [Nat.card_Icc, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  linarith

namespace Parameters

theorem innerBall_subset_spendingBall {d : ℕ} (p : Parameters d) :
    p.innerBall ⊆ ball 0 ((1 - 3 / (d : ℝ)) * p.R) := by
  apply ball_subset_ball
  have hR : 0 ≤ p.R := by unfold R; positivity
  have hdiv : 0 ≤ p.R / d := div_nonneg hR (by positivity)
  calc
    _ = (1 - 3 / (d : ℝ)) * p.R - p.R / d := by ring
    _ ≤ _ := sub_le_self _ hdiv

theorem escapeEvent_no_return_at_opportunity {d : ℕ} (p : Parameters d) (W : Path d)
    {s t : ℕ} {E : Set (Space d)}
    (hesc : (fun n => W (s + n)) ∈ p.escapeEvent E)
    (hdelay : s + ⌈40 * p.r ^ 2⌉₊ ≤ t) (horizon : t ≤ s + ⌊2 * p.R ^ 2⌋₊) :
    W t ∉ p.enlargedBall := by
  have hst : s ≤ t := by omega
  have hlo : 40 * p.r ^ 2 ≤ ((t - s : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40 * p.r ^ 2⌉₊ ≤ t - s by omega))
  have hhi : ((t - s : ℕ) : ℝ) ≤ 2 * p.R ^ 2 :=
    (by exact_mod_cast (show t - s ≤ ⌊2 * p.R ^ 2⌋₊ by omega) :
      ((t - s : ℕ) : ℝ) ≤ (⌊2 * p.R ^ 2⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  simpa only [Nat.add_sub_of_le hst] using hesc.2.2.1 (t - s) hlo hhi

theorem escapeEvent_occupation_lower_bound {d : ℕ} (p : Parameters d) (W : Path d)
    {s : ℕ} {E : Set (Space d)} (hR : 2 ≤ p.R ^ 2)
    (hesc : (fun n => W (s + n)) ∈ p.escapeEvent E) :
    ⌈p.R ^ 2 / 2⌉₊ ≤
      (occupationBlock W (ball 0 ((1 - 3 / (d : ℝ)) * p.R)) ⌊2 * p.R ^ 2⌋₊ s).card := by
  let J := Finset.Icc ⌈p.R ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊
  have hsub : J.image (fun n => s + n) ⊆
      occupationBlock W (ball 0 ((1 - 3 / (d : ℝ)) * p.R)) ⌊2 * p.R ^ 2⌋₊ s := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    have hn' := Finset.mem_Icc.mp hn
    have hlo : p.R ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn'.1)
    have hhi : (n : ℝ) ≤ 2 * p.R ^ 2 :=
      (by exact_mod_cast hn'.2 : (n : ℝ) ≤ (⌊2 * p.R ^ 2⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hnpos : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
      p.innerBall_subset_spendingBall (hesc.2.2.2 n hlo hhi)⟩
  calc
    _ ≤ J.card := late_window_card_ge_half hR
    _ = (J.image (fun n => s + n)).card :=
      (Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- This is a pathwise consequence of successful escape events, not a lower bound on
their conditional probability at the selected opportunities. -/
theorem escaping_opportunities_log_bound {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    (W : Path d) (S : Finset ℕ) (obstacle : ℕ → Set (Space d)) {τ : ℕ}
    (hτ : 0 < τ) (hstop : (τ : ℕ∞) ≤ shallowSpendingTime p.R W)
    (hstart : ∀ s ∈ S, s < τ ∧ W s ∈ p.enlargedBall)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s < t → s + ⌈40 * p.r ^ 2⌉₊ ≤ t)
    (hesc : ∀ s ∈ S, (fun n => W (s + n)) ∈ p.escapeEvent (obstacle s)) :
    (S.card : ℝ) < 2 * Real.log p.R ^ 3 + 1 := by
  have hR4 := (p.admissible_scale_bounds hp).2.2.2
  have hR0 : 0 ≤ p.R := by unfold R; positivity
  have hR1 : 1 ≤ p.R := by nlinarith
  exact successful_opportunities_log_bound p.R W p.enlargedBall S hR1 hτ hstop
    (Nat.le_ceil _) hstart hsep
    (fun s hs n hn hN => p.escapeEvent_no_return_at_opportunity W (hesc s hs) hn hN)
    (fun s hs => p.escapeEvent_occupation_lower_bound W (by linarith) (hesc s hs))

end Parameters
end Capacity
