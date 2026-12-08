import Capacity.DemonRepeatedAgreement

/-! Attempts can be retried as soon as their first disagreement is observed.
The geometric bound does not require waiting for the entire comparison
horizon before beginning the next attempt. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

def pairAttemptFailureBefore {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (config : Ω → Configuration d) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ s H t : ℕ) :
    Set (((E₁ × Record d) × (E₂ × Record d)) × (ℕ → Ω)) :=
  {p | ∃ k ≤ H, s + k ≤ t ∧
    samplePath config π₁ n₁ p.1.1 p.2 (s + k) - samplePath config π₁ n₁ p.1.1 p.2 s ≠
      samplePath config π₂ n₂ p.1.2 p.2 (s + k) - samplePath config π₂ n₂ p.1.2 p.2 s}

theorem pairAttemptFailureBefore_subset {d : ℕ} {Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (config : Ω → Configuration d) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ s H t : ℕ) :
    pairAttemptFailureBefore config π₁ n₁ π₂ n₂ s H t ⊆ pairAttemptFailure config π₁ n₁ π₂ n₂ s H := by
  rintro p ⟨k, hk, _, hne⟩
  exact ⟨k, hk, hne⟩

theorem pairAttemptFailureBefore_measurable {d : ℕ} {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {config : Ω → Configuration d} (hc : Measurable config) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) (default : Ω) (s H t : ℕ) :
    MeasurableSet[noiseFiltration t] (pairAttemptFailureBefore config π₁ n₁ π₂ n₂ s H t) := by
  have hm (j : ℕ) (hj : j ≤ t) : Measurable[noiseFiltration t]
      (fun p : ((E₁ × Record d) × (E₂ × Record d)) × (ℕ → Ω) =>
        (samplePath config π₁ n₁ p.1.1 p.2 j, samplePath config π₂ n₂ p.1.2 p.2 j)) :=
    (samplePair_endpoints_measurable_past hc π₁ hD₁ n₁ π₂ hD₂ n₂ default j).mono
      (noiseFiltration.mono hj) le_rfl
  let : MeasurableSpace (((E₁ × Record d) × (E₂ × Record d)) × (ℕ → Ω)) := noiseFiltration t
  unfold pairAttemptFailureBefore
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ H ∧ s + k ≤ t
  · simp only [hk.1, hk.2, true_and]
    have hnew := hm (s + k) hk.2
    have hold := hm s (by omega)
    exact (measurableSet_eq_fun
      ((measurable_fst.comp hnew).sub (measurable_fst.comp hold))
      ((measurable_snd.comp hnew).sub (measurable_snd.comp hold))).compl
  · convert MeasurableSet.empty using 1
    ext p
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    tauto

end Demon

theorem UnitPoissonCountLaw.demon_early_retry_failure_le
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ H : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsProbabilityMeasure σ]
    (τ : ℕ → ((E₁ × Demon.Record d) × (E₂ × Demon.Record d)) × (ℕ → Ω) → ℕ∞)
    (hτ : ∀ i, IsStoppingTime noiseFiltration (τ i))
    (hresolved : ∀ i j, i < j → ∀ p (s t : ℕ), τ i p = (s : ℕ∞) →
      τ j p = (t : ℕ∞) → p ∈ Demon.pairAttemptFailure config π₁ n₁ π₂ n₂ s H →
        p ∈ Demon.pairAttemptFailureBefore config π₁ n₁ π₂ n₂ s H t)
    (q : ℝ≥0∞)
    (hsmall : ∀ i (t : ℕ) p, τ i p = (t : ℕ∞) →
      Demon.pairFailureProbability μ config D₁ (n₁ + t) D₂ (n₂ + t) H
        (noiseRun (Demon.pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t) ≤ q)
    (N : ℕ) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
      (allAttemptsFailed τ (fun t => Demon.pairAttemptFailure config π₁ n₁ π₂ n₂ t H) N) ≤ q ^ N := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let F := fun s => Demon.pairAttemptFailure config π₁ n₁ π₂ n₂ s H
  let R := fun s t => Demon.pairAttemptFailureBefore config π₁ n₁ π₂ n₂ s H t
  have hR (s t : ℕ) : MeasurableSet[noiseFiltration t] (R s t) :=
    Demon.pairAttemptFailureBefore_measurable hc π₁ hD₁ n₁ π₂ hD₂ n₂
      (Classical.ofNonempty : Ω) s H t
  have hres : ∀ i j, i < j → ∀ p (s t : ℕ), τ i p = (s : ℕ∞) →
      τ j p = (t : ℕ∞) → p ∈ F s → s ≤ t ∧ p ∈ R s t := by
    intro i j hij p s t hs ht hf
    have h := hresolved i j hij p s t hs ht hf
    refine ⟨?_, h⟩
    obtain ⟨k, _, hkt, _⟩ := h
    omega
  change (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) (allAttemptsFailed τ F N) ≤ q ^ N
  induction N with
  | zero => simp [allAttemptsFailed_zero]
  | succ N ih =>
      rw [allAttemptsFailed_succ]
      have hB := allAttemptsFailed_measurable_of_resolved noiseFiltration τ hτ F R hR
        (fun s t => Demon.pairAttemptFailureBefore_subset config π₁ n₁ π₂ n₂ s H t) hres N
      have hb := hProcess.demon_sample_pair_stopped_disagreement_le hc hd π₁ hD₁ n₁ π₂ hD₂ n₂ H
        σ (τ N) (allAttemptsFailed τ F N) hB q (fun t p _ ht => hsmall N t p ht)
      calc
        _ ≤ q * (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
            (allAttemptsFailed τ F N ∩ {p | ∃ t : ℕ, τ N p = (t : ℕ∞)}) := hb
        _ ≤ q * (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) (allAttemptsFailed τ F N) := by
          gcongr
          exact inter_subset_left
        _ ≤ q * q ^ N := by gcongr
        _ = _ := (pow_succ' q N).symm

end Capacity
