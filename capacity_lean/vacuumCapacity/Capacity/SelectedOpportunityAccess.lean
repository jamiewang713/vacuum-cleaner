import Capacity.StoppedOpportunityInformation

/-! A conditional access bound at deterministic active times transfers to the selected
stopping times by partitioning over their finite values. This is a transfer theorem,
not a proof of the cleaner's missing conditional access bound. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity

theorem access_at_stoppingTime_from_active_times {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (f : Filtration ℕ m₀) (active success : ℕ → Set Ω)
    (hsuccess : ∀ s, MeasurableSet (success s)) {σ : Ω → WithTop ℕ}
    (hσ : IsStoppingTime f σ) (hselect : ∀ ω (s : ℕ), σ ω = s → ω ∈ active s)
    (α : ℝ≥0∞)
    (haccess : ∀ s (B : Set Ω), MeasurableSet[f s] B →
      α * μ (B ∩ active s) ≤ μ (B ∩ active s ∩ success s))
    (D : Set Ω) (hD : MeasurableSet[hσ.measurableSpace] D) :
    α * μ (D ∩ {ω | σ ω ≠ ⊤}) ≤
      μ (D ∩ {ω | ∃ s : ℕ, σ ω = s ∧ ω ∈ success s}) := by
  let B : ℕ → Set Ω := fun s => D ∩ {ω | σ ω = s}
  have hB (s) : MeasurableSet[f s] (B s) :=
    (hσ.measurableSet_inter_eq_iff D s).mp (hD.inter (hσ.measurableSet_eq' s))
  have hBglobal (s) : MeasurableSet (B s) := f.le s _ (hB s)
  have hdj : Pairwise (fun s t : ℕ => Disjoint (B s) (B t)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro ω hs ht
    apply hst
    exact_mod_cast hs.2.symm.trans ht.2
  have hstep (s : ℕ) : α * μ (B s) ≤ μ (B s ∩ success s) := by
    have hsub : B s ⊆ active s := fun ω hω => hselect ω s hω.2
    have h := haccess s (B s) (hB s)
    rwa [Set.inter_eq_left.mpr hsub] at h
  have hexists : D ∩ {ω | σ ω ≠ ⊤} = ⋃ s : ℕ, B s := by
    ext ω
    simp only [B, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hDω, hfinite⟩
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfinite
      exact ⟨s, hDω, hs.symm⟩
    · rintro ⟨s, hDω, hs⟩
      exact ⟨hDω, by simp [hs]⟩
  have hsucc : D ∩ {ω | ∃ s : ℕ, σ ω = s ∧ ω ∈ success s} =
      ⋃ s : ℕ, B s ∩ success s := by
    ext ω
    simp only [B, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    tauto
  rw [hexists, hsucc, measure_iUnion hdj hBglobal]
  calc
    _ = ∑' s : ℕ, α * μ (B s) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' s : ℕ, μ (B s ∩ success s) := ENNReal.tsum_le_tsum hstep
    _ = _ := (measure_iUnion
      (fun s t hst => (hdj hst).mono Set.inter_subset_left Set.inter_subset_left)
      (fun s => (hBglobal s).inter (hsuccess s))).symm

theorem selected_countingSuccess_access
    {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (f : Filtration ℕ m₀) (W : Ω → ℕ → X)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n))
    (active : Ω → ℕ → Prop) (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n})
    {G E : Set X} (hG : MeasurableSet G) (hE : MeasurableSet E)
    {gap : ℕ} (hgap : 0 < gap) (H m : ℕ) (α : ℝ≥0∞)
    (haccess : ∀ s (B : Set Ω), MeasurableSet[f s] B →
      α * μ (B ∩ {ω | active ω s}) ≤
        μ (B ∩ {ω | active ω s} ∩ {ω | countingSuccess (W ω) G E gap H m s}))
    (k : ℕ) (D : Set Ω)
    (hD : MeasurableSet[selectedOpportunityFiltration f active hactive gap k] D) :
    α * μ (D ∩ {ω | selectedOpportunityTime (active ω) gap k ≠ ⊤}) ≤
      μ (D ∩ countingSuccessAt W (fun ω => selectedOpportunityTime (active ω) gap k) G E gap H m) := by
  exact access_at_stoppingTime_from_active_times μ f (fun s => {ω | active ω s})
    (fun s => {ω | countingSuccess (W ω) G E gap H m s})
    (fun s => f.le (s + H) _ (measurableSet_countingSuccess_by_horizon f W hW hG hE gap H m s))
    (isStoppingTime_selectedOpportunityTime f active hactive gap k)
    (fun ω _ hs => selectedOpportunityTime_active (active ω) hgap hs)
    α haccess D hD

end Capacity
