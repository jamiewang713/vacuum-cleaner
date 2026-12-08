import Capacity.SelectedTrialBound

/-! Greedy selection of active times separated by a fixed gap. A successful
trial prevents another origin in its window and spends a specified number
of visits. At most one successful window can straddle the observation time. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity.Paper62

theorem selected_success_spend {Ω X : Type*} (W : Ω → ℕ → X) (active : Ω → ℕ → Prop)
    (G U : Set X) (locality : ∀ ω n, active ω n → W ω n ∈ G)
    {m : ℕ} (hm : 0 < m) (H j N τ : ℕ) (ω : Ω)
    (hN : N ≤ (keptOpportunities (active ω) m τ).card) :
    j * trialSuccessCount (selectedTrialFailure W active G U m H j) N ω ≤
      (occupationBefore (W ω) U τ).card + j := by
  let a (i : ℕ) := WithTop.untopD 0 (selectedOpportunityTime (active ω) m i)
  have before (i : ℕ) (hi : i < N) : selectedOpportunityTime (active ω) m i < τ :=
    (selectedOpportunityTime_lt_iff ..).mpr (hi.trans_le hN)
  have ha (i : ℕ) (hi : i < N) : selectedOpportunityTime (active ω) m i = a i := by
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (before i hi))
    simp only [a,← hk,WithTop.untopD_coe]
    rfl
  have sep {i k : ℕ} (hik : i < k) (hk : k < N) : a i + m ≤ a k :=
    selectedOpportunityTime_separated _ hm hik (ha i (hik.trans hk)) (ha k hk)
  let I := (Finset.range N).filter (fun i => countingSuccess (W ω) G U m H j (a i))
  have hiN {i : ℕ} (hi : i ∈ I) : i < N := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have inj : InjOn a I := by
    intro i hi k hk he
    rcases lt_trichotomy i k with hik|hik|hki
    · have := sep hik (hiN hk); omega
    · exact hik
    · have := sep hki (hiN hi); omega
  have act {i : ℕ} (hi : i ∈ I) : W ω (a i) ∈ G :=
    locality ω _ (selectedOpportunityTime_active _ hm (ha i (hiN hi)))
  have bud := successful_opportunities_count_le (W ω) G U (I.image a) (gap := m) (H := H) (τ := τ) (m := j)
    (by
      rintro _ hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      have hb := before i (hiN hi)
      rw [ha i (hiN hi)] at hb
      exact ⟨by exact_mod_cast hb,act hi⟩)
    (by
      intro s hs t ht hst
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
      apply sep _ (hiN hk)
      rcases lt_trichotomy i k with hik|hik|hki
      · exact hik
      · subst k; omega
      · have := sep hki (hiN hi); omega)
    (by
      rintro _ hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_filter.mp hi).2.1)
    (by
      rintro _ hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_filter.mp hi).2.2)
  rw [Finset.card_image_iff.mpr inj] at bud
  rw [selected_trialSuccessCount_eq_of_finite W active G U m H j N ω a ha]
  exact bud

/-- On a path with at most K spending visits, many active times require
many selected trials but few successes. The bound is uniform in the
observed prefix, and play continues after that prefix. -/
theorem separated_active_count_tail {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (W : Ω → ℕ → X) (hW : ∀ n, Measurable[f n] (fun ω => W ω n))
    (active : Ω → ℕ → Prop) (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n})
    {G U : Set X} (hG : MeasurableSet G) (hU : MeasurableSet U)
    (locality : ∀ ω n, active ω n → W ω n ∈ G)
    {m j : ℕ} (hm : 0 < m) (hj : 0 < j) (H K N : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (access : ∀ s (B : Set Ω), MeasurableSet[f s] B →
      ENNReal.ofReal p * μ (B ∩ {ω | active ω s}) ≤
        μ (B ∩ {ω | active ω s} ∩ {ω | countingSuccess (W ω) G U m H j s})) :
    μ {ω | ∃ τ : ℕ, (occupationBefore (W ω) U τ).card ≤ K ∧
      m*N ≤ ((Finset.range τ).filter (active ω)).card} ≤
      ENNReal.ofReal (Real.exp (((K/j+1 : ℕ) : ℝ) - p*N/2)) := by
  apply le_trans (measure_mono ?_)
    (selected_trialSuccessCount_exp_tail μ f W hW active hactive hG hU locality hm H j hp₀ hp₁ access N (K/j+1))
  rintro ω ⟨τ,hK,hN⟩
  have many := hN.trans (active_count_le_gap_mul_kept (active ω) hm τ)
  have bud := selected_success_spend W active G U locality hm H j N τ ω ((Nat.mul_le_mul_left_iff hm).mp many)
  have h := (Nat.le_div_iff_mul_le hj).mpr
    (show trialSuccessCount (selectedTrialFailure W active G U m H j) N ω * j ≤ K+j by
      rw [Nat.mul_comm]
      exact bud.trans (Nat.add_le_add_right hK j))
  simpa [Nat.add_div_right _ hj] using h

end Capacity.Paper62
