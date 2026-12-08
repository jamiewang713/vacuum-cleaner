import Capacity.DemonSampledLaw
import Capacity.NoiseRunRestart

/-! Conditional multi-search agreement inside the continuing shared-stream
coupling. Events may depend on the entire joint revealed search history. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

theorem commonStepRun_add {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]
    (π : Policy d D E) (n : ℕ) (o : E × Record d) (Q : ℕ → Configuration d) (t k : ℕ) :
    commonStepRun π (n + t) (commonStepRun π n o Q t) (fun j => Q (t + j)) k =
      commonStepRun π n o Q (t + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [commonStepRun, Nat.add_assoc, ih]
      rfl

theorem samplePath_restart {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (config : Ω → Configuration d) {D : Set (Space d)} (π : Policy d D E)
    (n : ℕ) (o : E × Record d) (ω : ℕ → Ω) (t k : ℕ) :
    samplePath config π (n + t) (commonStepRun π n o (fun j => config (ω j)) t)
      (noiseTail t ω) k = samplePath config π n o ω (t + k) := by
  unfold samplePath noiseTail
  rw [commonStepRun_add, Nat.add_assoc]

def pairSearchSample {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (config : Ω → Configuration d) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ k : ℕ)
    (p : ((E₁ × Record d) × (E₂ × Record d)) × Ω) : (E₁ × Record d) × (E₂ × Record d) :=
  (searchSample config π₁ n₁ k (p.1.1, p.2), searchSample config π₂ n₂ k (p.1.2, p.2))

theorem measurable_pairSearchSample {d : ℕ} {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {config : Ω → Configuration d} (hc : Measurable config) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ k : ℕ) :
    Measurable (pairSearchSample config π₁ n₁ π₂ n₂ k) :=
  ((measurable_searchSample hc π₁ hD₁ n₁ k).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      ((measurable_searchSample hc π₂ hD₂ n₂ k).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem pairSearchRun_eq {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (config : Ω → Configuration d) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ : ℕ)
    (o : (E₁ × Record d) × (E₂ × Record d)) (ω : ℕ → Ω) (k : ℕ) :
    noiseRun (pairSearchSample config π₁ n₁ π₂ n₂) o ω k =
      (commonStepRun π₁ n₁ o.1 (fun j => config (ω j)) k,
        commonStepRun π₂ n₂ o.2 (fun j => config (ω j)) k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [noiseRun, ih]; rfl

def pairSampleFailure {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (config : Ω → Configuration d) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ H : ℕ) :
    Set (((E₁ × Record d) × (E₂ × Record d)) × (ℕ → Ω)) :=
  {p | ∃ k ≤ H, samplePath config π₁ n₁ p.1.1 p.2 k - p.1.1.2.2 n₁ ≠
    samplePath config π₂ n₂ p.1.2 p.2 k - p.1.2.2.2 n₂}

theorem measurableSet_pairSampleFailure {d : ℕ} {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {config : Ω → Configuration d} (hc : Measurable config) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ H : ℕ) :
    MeasurableSet (pairSampleFailure config π₁ n₁ π₂ n₂ H) := by
  have hY := measurable_samplePair hc π₁ hD₁ n₁ π₂ hD₂ n₂
  unfold pairSampleFailure
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ H
  · simp only [hk, true_and]
    exact (measurableSet_eq_fun
      ((((measurable_pi_apply k).comp measurable_fst).comp hY).sub (by fun_prop))
      ((((measurable_pi_apply k).comp measurable_snd).comp hY).sub (by fun_prop))).compl
  · simp only [hk, false_and, ofPred_false]
    exact MeasurableSet.empty

def pairFailureProbability {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (D₁ : Set (Space d)) (n₁ : ℕ)
    (D₂ : Set (Space d)) (n₂ H : ℕ) (o : (E₁ × Record d) × (E₂ × Record d)) : ℝ≥0∞ :=
  poissonGreedyLaw μ config 0 {w | (o.1.2, w) ∈ couplingFailureTest D₁ n₁ H} +
    poissonGreedyLaw μ config 0 {w | (o.2.2, w) ∈ couplingFailureTest D₂ n₂ H}

theorem measurable_pairFailureProbability {d : ℕ} {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ : Measure Ω) (config : Ω → Configuration d) [SFinite (poissonGreedyLaw μ config 0)]
    {D₁ D₂ : Set (Space d)} (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (hD₂ : MeasurableSet D₂) (n₂ H : ℕ) :
    Measurable (pairFailureProbability (E₁ := E₁) (E₂ := E₂) μ config D₁ n₁ D₂ n₂ H) :=
  ((measurable_measure_prodMk_left (measurableSet_couplingFailureTest hD₁ n₁ H)).comp
    (measurable_snd.comp measurable_fst)).add
      ((measurable_measure_prodMk_left (measurableSet_couplingFailureTest hD₂ n₂ H)).comp
        (measurable_snd.comp measurable_snd))

end Demon

theorem UnitPoissonCountLaw.demon_sample_pair_past_disagreement_le
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ t H : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsFiniteMeasure σ]
    {B : Set (((E₁ × Demon.Record d) × (E₂ × Demon.Record d)) × (ℕ → Ω))}
    (hB : MeasurableSet[MeasurableSpace.comap (noisePast t) inferInstance] B) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) {p | p ∈ B ∧ ∃ k ≤ H,
      Demon.samplePath config π₁ n₁ p.1.1 p.2 (t + k) - Demon.samplePath config π₁ n₁ p.1.1 p.2 t ≠
        Demon.samplePath config π₂ n₂ p.1.2 p.2 (t + k) - Demon.samplePath config π₂ n₂ p.1.2 p.2 t} ≤
      ∫⁻ p in B, Demon.pairFailureProbability μ config D₁ (n₁ + t) D₂ (n₂ + t) H
        (noiseRun (Demon.pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t)
          ∂(σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) := by
  have : IsProbabilityMeasure (poissonGreedyLaw μ config 0) := hProcess.greedyLaw_isProbabilityMeasure 0
  have h := noiseRun_past_event_bound σ μ (Demon.pairSearchSample config π₁ n₁ π₂ n₂)
    (Demon.measurable_pairSearchSample hc π₁ hD₁ n₁ π₂ hD₂ n₂) t hB
    (Demon.measurableSet_pairSampleFailure hc π₁ hD₁ (n₁ + t) π₂ hD₂ (n₂ + t) H)
    (Demon.measurable_pairFailureProbability μ config hD₁ (n₁ + t) hD₂ (n₂ + t) H)
    (fun o => hProcess.demon_sample_pair_disagreement_le hc hd π₁ hD₁ (n₁ + t) o.1
      π₂ hD₂ (n₂ + t) o.2 H)
  have heq (p : ((E₁ × Demon.Record d) × (E₂ × Demon.Record d)) × (ℕ → Ω)) :
      (noiseRun (Demon.pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t, noiseTail t p.2) ∈
          Demon.pairSampleFailure config π₁ (n₁ + t) π₂ (n₂ + t) H ↔
        ∃ k ≤ H, Demon.samplePath config π₁ n₁ p.1.1 p.2 (t + k) -
          Demon.samplePath config π₁ n₁ p.1.1 p.2 t ≠
            Demon.samplePath config π₂ n₂ p.1.2 p.2 (t + k) -
              Demon.samplePath config π₂ n₂ p.1.2 p.2 t := by
    rw [Demon.pairSearchRun_eq]
    simp only [Demon.pairSampleFailure, mem_ofPred_eq, Demon.samplePath_restart]
    rfl
  simpa only [heq] using h

end Capacity
