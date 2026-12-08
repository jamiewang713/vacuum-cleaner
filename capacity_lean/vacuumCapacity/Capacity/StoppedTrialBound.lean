import Capacity.AdaptedTrialBound

/-! A random finite number of trials may be extended by certain successes. This permits
the adapted lower-tail bound to control the number of actual opportunities without
conditioning on their existence. The conditional access estimate remains a premise. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity

def availableTrial {Ω : Type*} (M : Ω → ℕ) (n : ℕ) : Set Ω := {ω | n < M ω}

def stoppedTrialFailure {Ω : Type*} (M : Ω → ℕ) (success : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  availableTrial M n \ success n

theorem measurableSet_stoppedTrialFailure {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (f : Filtration ℕ m₀) (M : Ω → ℕ) (success : ℕ → Set Ω)
    (havailable : ∀ n, MeasurableSet[f n] (availableTrial M n))
    (hresolved : ∀ n, MeasurableSet[f (n + 1)] (availableTrial M n ∩ success n)) (n : ℕ) :
    MeasurableSet[f (n + 1)] (stoppedTrialFailure M success n) := by
  have heq : stoppedTrialFailure M success n =
      availableTrial M n \ (availableTrial M n ∩ success n) := by
    ext ω
    simp only [stoppedTrialFailure, mem_sdiff, mem_inter_iff]
    tauto
  rw [heq]
  exact (f.mono (by omega) _ (havailable n)).diff (hresolved n)

theorem stoppedTrialFailure_observation_bound {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Filtration ℕ m₀)
    (M : Ω → ℕ) (success : ℕ → Set Ω)
    (hresolved : ∀ n, MeasurableSet[f (n + 1)] (availableTrial M n ∩ success n))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (haccess : ∀ n (B : Set Ω), MeasurableSet[f n] B →
      ENNReal.ofReal α * μ (B ∩ availableTrial M n) ≤
        μ (B ∩ availableTrial M n ∩ success n))
    (n : ℕ) (B : Set Ω) (hB : MeasurableSet[f n] B) :
    μ (B ∩ stoppedTrialFailure M success n) ≤ ENNReal.ofReal (1 - α) * μ B := by
  have hA : MeasurableSet (availableTrial M n ∩ success n) := f.le (n + 1) _ (hresolved n)
  have haccess' : ENNReal.ofReal α * μ (B ∩ availableTrial M n) ≤
      μ ((B ∩ availableTrial M n) ∩ (availableTrial M n ∩ success n)) := by
    have heq : (B ∩ availableTrial M n) ∩ (availableTrial M n ∩ success n) =
        B ∩ availableTrial M n ∩ success n := by
      ext ω
      simp only [mem_inter_iff]
      tauto
    rw [heq]
    exact haccess n B hB
  have hfail := failure_bound_of_success_bound μ hA hα0 hα1 haccess'
  have heq : B ∩ stoppedTrialFailure M success n =
      (B ∩ availableTrial M n) ∩ (availableTrial M n ∩ success n)ᶜ := by
    ext ω
    simp only [stoppedTrialFailure, mem_inter_iff, mem_sdiff, mem_compl_iff]
    tauto
  rw [heq]
  exact hfail.trans (by gcongr; exact Set.inter_subset_left)

theorem stopped_trialSuccessCount_eq {Ω : Type*} (M : Ω → ℕ) (success : ℕ → Set Ω)
    (N : ℕ) (ω : Ω) (hN : N ≤ M ω) :
    trialSuccessCount (stoppedTrialFailure M success) N ω =
      ((Finset.range N).filter (fun n => ω ∈ success n)).card := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
      have hprev := ih (by omega)
      have havailable : ω ∈ availableTrial M N := by exact (show N < M ω by omega)
      rw [trialSuccessCount_succ, hprev, Finset.range_add_one, Finset.filter_insert]
      by_cases hs : ω ∈ success N
      · simp [stoppedTrialFailure, havailable, hs]
      · simp [stoppedTrialFailure, havailable, hs]

/-- If N trials occur and they have at most k successes, the lower-tail estimate
applies to the extended adapted sequence with no existence-conditioning factor. -/
theorem stopped_trials_few_successes_tail {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (M : Ω → ℕ) (success : ℕ → Set Ω)
    (havailable : ∀ n, MeasurableSet[f n] (availableTrial M n))
    (hresolved : ∀ n, MeasurableSet[f (n + 1)] (availableTrial M n ∩ success n))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (haccess : ∀ n (B : Set Ω), MeasurableSet[f n] B →
      ENNReal.ofReal α * μ (B ∩ availableTrial M n) ≤
        μ (B ∩ availableTrial M n ∩ success n))
    (N k : ℕ) :
    μ {ω | N ≤ M ω ∧ ((Finset.range N).filter (fun n => ω ∈ success n)).card ≤ k} ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) - α * N / 2)) := by
  apply (measure_mono ?_).trans (adapted_trialSuccessCount_exp_tail μ f
    (stoppedTrialFailure M success) (measurableSet_stoppedTrialFailure f M success havailable hresolved)
    hα1 (stoppedTrialFailure_observation_bound μ f M success hresolved hα0 hα1 haccess) N k)
  rintro ω ⟨hN, hsuccess⟩
  change trialSuccessCount (stoppedTrialFailure M success) N ω ≤ k
  rwa [stopped_trialSuccessCount_eq M success N ω hN]

theorem stopped_trial_count_tail {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (M : Ω → ℕ) (success : ℕ → Set Ω)
    (havailable : ∀ n, MeasurableSet[f n] (availableTrial M n))
    (hresolved : ∀ n, MeasurableSet[f (n + 1)] (availableTrial M n ∩ success n))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (haccess : ∀ n (B : Set Ω), MeasurableSet[f n] B →
      ENNReal.ofReal α * μ (B ∩ availableTrial M n) ≤
        μ (B ∩ availableTrial M n ∩ success n))
    (N k : ℕ)
    (hcount : ∀ ω, N ≤ M ω → ((Finset.range N).filter (fun n => ω ∈ success n)).card ≤ k)
    {u : ℝ} (hbudget : 2 * ((k : ℝ) + u) ≤ α * N) :
    μ {ω | N ≤ M ω} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  calc
    _ ≤ μ {ω | N ≤ M ω ∧ ((Finset.range N).filter (fun n => ω ∈ success n)).card ≤ k} :=
      measure_mono (fun ω hω => ⟨hω, hcount ω hω⟩)
    _ ≤ ENNReal.ofReal (Real.exp ((k : ℝ) - α * N / 2)) :=
      stopped_trials_few_successes_tail μ f M success havailable hresolved hα0 hα1 haccess N k
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

end Capacity
