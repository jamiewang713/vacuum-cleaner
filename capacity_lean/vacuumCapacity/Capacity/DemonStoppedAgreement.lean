import Capacity.DemonSampledStopping
import Capacity.SelectedFailureBound

/-! The continuing two-demon coupling at a joint past-selected time. Its
multi-search failure bound is conditional on the stopped past; missing
attempts at infinity contribute no mass. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

def pairAttemptFailure {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (config : Ω → Configuration d) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ t H : ℕ) :
    Set (((E₁ × Record d) × (E₂ × Record d)) × (ℕ → Ω)) :=
  {p | ∃ k ≤ H, samplePath config π₁ n₁ p.1.1 p.2 (t + k) - samplePath config π₁ n₁ p.1.1 p.2 t ≠
    samplePath config π₂ n₂ p.1.2 p.2 (t + k) - samplePath config π₂ n₂ p.1.2 p.2 t}

end Demon

theorem UnitPoissonCountLaw.demon_sample_pair_stopped_disagreement_le
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ H : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsFiniteMeasure σ]
    (τ : ((E₁ × Demon.Record d) × (E₂ × Demon.Record d)) × (ℕ → Ω) → ℕ∞)
    (B : Set (((E₁ × Demon.Record d) × (E₂ × Demon.Record d)) × (ℕ → Ω)))
    (hB : ∀ t : ℕ, MeasurableSet[MeasurableSpace.comap (noisePast t) inferInstance]
      (B ∩ {p | τ p = (t : ℕ∞)})) (q : ℝ≥0∞)
    (hsmall : ∀ (t : ℕ) p, p ∈ B → τ p = (t : ℕ∞) →
      Demon.pairFailureProbability μ config D₁ (n₁ + t) D₂ (n₂ + t) H
        (noiseRun (Demon.pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t) ≤ q) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
        {p | p ∈ B ∧ ∃ t : ℕ, τ p = (t : ℕ∞) ∧
          p ∈ Demon.pairAttemptFailure config π₁ n₁ π₂ n₂ t H} ≤
      q * (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
        (B ∩ {p | ∃ t : ℕ, τ p = (t : ℕ∞)}) := by
  have hB₀ (t : ℕ) : MeasurableSet (B ∩ {p | τ p = (t : ℕ∞)}) :=
    (measurable_noisePast t).comap_le _ (hB t)
  apply selected_time_failure_le _ τ B
    (fun t => Demon.pairAttemptFailure config π₁ n₁ π₂ n₂ t H) q hB₀
  intro t
  have h := hProcess.demon_sample_pair_past_disagreement_le hc hd π₁ hD₁ n₁ π₂ hD₂ n₂ t H σ (hB t)
  apply h.trans
  calc
    _ ≤ ∫⁻ _ in B ∩ {p | τ p = (t : ℕ∞)}, q
        ∂(σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) :=
      setLIntegral_mono' (hB₀ t) (fun p hp => hsmall t p hp.1 hp.2)
    _ = _ := setLIntegral_const _ q

end Capacity
