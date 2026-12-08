import Capacity.SelectedOpportunityAccess
import Capacity.AdaptedTrialBound

/-! Concentration for the actual forward greedy selection rule from a conditional
access bound at active times. Trial-information properties, including termination,
are derived here instead of assumed separately. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity

def selectedTrialFailure {Ω X : Type*} (W : Ω → ℕ → X) (active : Ω → ℕ → Prop)
    (G E : Set X) (gap H m k : ℕ) : Set Ω :=
  {ω | selectedOpportunityTime (active ω) gap k ≠ ⊤} \
    countingSuccessAt W (fun ω => selectedOpportunityTime (active ω) gap k) G E gap H m

theorem selected_trialSuccessCount_eq_of_finite {Ω X : Type*}
    (W : Ω → ℕ → X) (active : Ω → ℕ → Prop) (G E : Set X) (gap H m N : ℕ)
    (ω : Ω) (origin : ℕ → ℕ)
    (horigin : ∀ i < N, selectedOpportunityTime (active ω) gap i = origin i) :
    trialSuccessCount (selectedTrialFailure W active G E gap H m) N ω =
      ((Finset.range N).filter (fun i => countingSuccess (W ω) G E gap H m (origin i))).card := by
  classical
  rw [trialSuccessCount_eq_card]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hσ := horigin i (Finset.mem_range.mp hi)
  simp only [selectedTrialFailure, mem_sdiff, mem_ofPred_eq, countingSuccessAt]
  rw [hσ]
  simp

theorem measurableSet_selectedTrialFailure
    {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
    (f : Filtration ℕ m₀) (W : Ω → ℕ → X)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n))
    (active : Ω → ℕ → Prop) (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n})
    {G E : Set X} (hG : MeasurableSet G) (hE : MeasurableSet E)
    (hlocal : ∀ ω n, active ω n → W ω n ∈ G)
    {gap : ℕ} (hgap : 0 < gap) (H m k : ℕ) :
    MeasurableSet[selectedOpportunityFiltration f active hactive gap (k + 1)]
      (selectedTrialFailure W active G E gap H m k) :=
  ((selectedOpportunityFiltration f active hactive gap).mono (Nat.le_succ k) _
    (measurableSet_selectedOpportunity_exists f active hactive gap k)).diff
      (measurableSet_selected_countingSuccessAt f W hW active hactive hG hE hlocal hgap H m k)

theorem selectedTrialFailure_observation_bound
    {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Filtration ℕ m₀) (W : Ω → ℕ → X)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n))
    (active : Ω → ℕ → Prop) (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n})
    {G E : Set X} (hG : MeasurableSet G) (hE : MeasurableSet E)
    {gap : ℕ} (hgap : 0 < gap) (H m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (haccess : ∀ s (B : Set Ω), MeasurableSet[f s] B →
      ENNReal.ofReal α * μ (B ∩ {ω | active ω s}) ≤
        μ (B ∩ {ω | active ω s} ∩ {ω | countingSuccess (W ω) G E gap H m s}))
    (k : ℕ) (D : Set Ω)
    (hD : MeasurableSet[selectedOpportunityFiltration f active hactive gap k] D) :
    μ (D ∩ selectedTrialFailure W active G E gap H m k) ≤
      ENNReal.ofReal (1 - α) * μ D := by
  let A := countingSuccessAt W (fun ω => selectedOpportunityTime (active ω) gap k) G E gap H m
  let V := {ω | selectedOpportunityTime (active ω) gap k ≠ ⊤}
  have hA : MeasurableSet A := (iSup_le f.le) _
    (measurableSet_countingSuccessAt_iSup f W hW
      (isStoppingTime_selectedOpportunityTime f active hactive gap k) hG hE gap H m)
  have hAV : A ⊆ V := by
    rintro ω ⟨s, hs, _⟩
    change selectedOpportunityTime (active ω) gap k ≠ ⊤
    simp [hs]
  have haccess' : ENNReal.ofReal α * μ (D ∩ V) ≤ μ ((D ∩ V) ∩ A) := by
    have heq : (D ∩ V) ∩ A = D ∩ A := by
      rw [Set.inter_assoc, Set.inter_eq_right.mpr hAV]
    rw [heq]
    exact selected_countingSuccess_access μ f W hW active hactive hG hE hgap H m
      (ENNReal.ofReal α) haccess k D hD
  have hfail := failure_bound_of_success_bound μ hA hα0 hα1 haccess'
  change μ (D ∩ (V \ A)) ≤ _
  rw [Set.sdiff_eq, ← Set.inter_assoc]
  exact hfail.trans (by gcongr; exact Set.inter_subset_left)

theorem selected_trialSuccessCount_exp_tail
    {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀) (W : Ω → ℕ → X)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n))
    (active : Ω → ℕ → Prop) (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n})
    {G E : Set X} (hG : MeasurableSet G) (hE : MeasurableSet E)
    (hlocal : ∀ ω n, active ω n → W ω n ∈ G)
    {gap : ℕ} (hgap : 0 < gap) (H m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (haccess : ∀ s (B : Set Ω), MeasurableSet[f s] B →
      ENNReal.ofReal α * μ (B ∩ {ω | active ω s}) ≤
        μ (B ∩ {ω | active ω s} ∩ {ω | countingSuccess (W ω) G E gap H m s}))
    (N k : ℕ) :
    μ {ω | trialSuccessCount (selectedTrialFailure W active G E gap H m) N ω ≤ k} ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) - α * N / 2)) :=
  adapted_trialSuccessCount_exp_tail μ (selectedOpportunityFiltration f active hactive gap)
    (selectedTrialFailure W active G E gap H m)
    (measurableSet_selectedTrialFailure f W hW active hactive hG hE hlocal hgap H m) hα1
    (selectedTrialFailure_observation_bound μ f W hW active hactive hG hE hgap H m hα0 hα1 haccess) N k

end Capacity
