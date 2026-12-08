import Capacity.DemonStoppedAgreement
import Capacity.RepeatedCouplingTrials

/-! A geometric failure bound for separated attempts in the continuing
two-demon coupling. Stopping rules can depend on both full histories. The
small-error bound is an explicit geometric premise, not an axiom. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

theorem samplePair_endpoints_measurable_past {d : ℕ} {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {config : Ω → Configuration d} (hc : Measurable config) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) (default : Ω) (k : ℕ) :
    Measurable[noiseFiltration k]
      (fun p : ((E₁ × Record d) × (E₂ × Record d)) × (ℕ → Ω) =>
        (samplePath config π₁ n₁ p.1.1 p.2 k, samplePath config π₂ n₂ p.1.2 p.2 k)) := by
  have hR := noiseRun_measurable_past (pairSearchSample config π₁ n₁ π₂ n₂)
    (measurable_pairSearchSample hc π₁ hD₁ n₁ π₂ hD₂ n₂) default k
  have he : Measurable (fun o : (E₁ × Record d) × (E₂ × Record d) =>
      (o.1.2.2 (n₁ + k), o.2.2.2 (n₂ + k))) := by fun_prop
  have h := he.comp hR
  simpa only [Function.comp_def, pairSearchRun_eq, samplePath] using h

theorem pairAttemptFailure_measurable_at_end {d : ℕ} {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {config : Ω → Configuration d} (hc : Measurable config) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) (default : Ω) (t H : ℕ) :
    MeasurableSet[noiseFiltration (t + H)] (pairAttemptFailure config π₁ n₁ π₂ n₂ t H) := by
  have hm (j : ℕ) (hj : j ≤ t + H) : Measurable[noiseFiltration (t + H)]
      (fun p : ((E₁ × Record d) × (E₂ × Record d)) × (ℕ → Ω) =>
        (samplePath config π₁ n₁ p.1.1 p.2 j, samplePath config π₂ n₂ p.1.2 p.2 j)) :=
    (samplePair_endpoints_measurable_past hc π₁ hD₁ n₁ π₂ hD₂ n₂ default j).mono
      (noiseFiltration.mono hj) le_rfl
  let : MeasurableSpace (((E₁ × Record d) × (E₂ × Record d)) × (ℕ → Ω)) := noiseFiltration (t + H)
  unfold pairAttemptFailure
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ H
  · simp only [hk, true_and]
    have hnew := hm (t + k) (by omega)
    have hold := hm t (by omega)
    exact (measurableSet_eq_fun
      ((measurable_fst.comp hnew).sub (measurable_fst.comp hold))
      ((measurable_snd.comp hnew).sub (measurable_snd.comp hold))).compl
  · simp only [hk, false_and, ofPred_false]
    exact MeasurableSet.empty

end Demon

theorem UnitPoissonCountLaw.demon_repeated_attempts_failure_le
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
    (hsep : ∀ i j, i < j → ∀ p (s t : ℕ), τ i p = (s : ℕ∞) →
      τ j p = (t : ℕ∞) → s + H ≤ t)
    (q : ℝ≥0∞)
    (hsmall : ∀ i (t : ℕ) p, τ i p = (t : ℕ∞) →
      Demon.pairFailureProbability μ config D₁ (n₁ + t) D₂ (n₂ + t) H
        (noiseRun (Demon.pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t) ≤ q)
    (N : ℕ) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
      (allAttemptsFailed τ (fun t => Demon.pairAttemptFailure config π₁ n₁ π₂ n₂ t H) N) ≤ q ^ N := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let F := fun t => Demon.pairAttemptFailure config π₁ n₁ π₂ n₂ t H
  have hF (t : ℕ) : MeasurableSet[noiseFiltration (t + H)] (F t) :=
    Demon.pairAttemptFailure_measurable_at_end hc π₁ hD₁ n₁ π₂ hD₂ n₂
      (Classical.ofNonempty : Ω) t H
  change (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) (allAttemptsFailed τ F N) ≤ q ^ N
  induction N with
  | zero => simp [allAttemptsFailed_zero]
  | succ N ih =>
      rw [allAttemptsFailed_succ]
      have hB := allAttemptsFailed_measurable_at_next noiseFiltration τ hτ F H hF hsep N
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
