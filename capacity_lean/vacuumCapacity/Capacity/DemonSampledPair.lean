import Capacity.DemonSampledTranslation

/-! Two demons driven by the same independent search stream have matching
increments until a common reference path meets one of their retained old
histories or leaves one of their domains. The bound holds for arbitrary
saved records and integrates over any joint distribution of those records. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.demon_sample_pair_disagreement_le
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ) (o₁ : E₁ × Demon.Record d)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) (o₂ : E₂ × Demon.Record d)
    (H : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)) {ω | ∃ k ≤ H,
      Demon.samplePath config π₁ n₁ o₁ ω k - o₁.2.2 n₁ ≠
        Demon.samplePath config π₂ n₂ o₂ ω k - o₂.2.2 n₂} ≤
      poissonGreedyLaw μ config 0 {w | (o₁.2, w) ∈ Demon.couplingFailureTest D₁ n₁ H} +
      poissonGreedyLaw μ config 0 {w | (o₂.2, w) ∈ Demon.couplingFailureTest D₂ n₂ H} := by
  let V₁ := fun ω => Demon.referenceSample config D₁ (o₁.2.2 n₁, ω)
  let V₂ := fun ω => Demon.referenceSample config D₂ (o₂.2.2 n₂, ω)
  let A₁ : Set (ℕ → Ω) := {ω | ∃ k ≤ H, Demon.samplePath config π₁ n₁ o₁ ω k ≠ V₁ ω k}
  let A₂ : Set (ℕ → Ω) := {ω | ∃ k ≤ H, Demon.samplePath config π₂ n₂ o₂ ω k ≠ V₂ ω k}
  have hsub : {ω | ∃ k ≤ H,
      Demon.samplePath config π₁ n₁ o₁ ω k - o₁.2.2 n₁ ≠
        Demon.samplePath config π₂ n₂ o₂ ω k - o₂.2.2 n₂} ⊆ A₁ ∪ A₂ := by
    intro ω hbad
    by_contra hnone
    obtain ⟨k, hk, hne⟩ := hbad
    have h₁ : Demon.samplePath config π₁ n₁ o₁ ω k = V₁ ω k := by
      by_contra h
      exact hnone (Or.inl ⟨k, hk, h⟩)
    have h₂ : Demon.samplePath config π₂ n₂ o₂ ω k = V₂ ω k := by
      by_contra h
      exact hnone (Or.inr ⟨k, hk, h⟩)
    apply hne
    rw [h₁, h₂]
    exact congrFun (Demon.referenceIncrementSample_eq config D₁ D₂
      (o₁.2.2 n₁) (o₂.2.2 n₂) ω) k
  exact (measure_mono hsub).trans ((measure_union_le A₁ A₂).trans
    (add_le_add (hProcess.demon_sample_disagreement_le hc hd π₁ hD₁ n₁ o₁ H)
      (hProcess.demon_sample_disagreement_le hc hd π₂ hD₂ n₂ o₂ H)))

theorem UnitPoissonCountLaw.demon_sample_pair_mixture_disagreement_le
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) (H : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsFiniteMeasure σ] :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) {p | ∃ k ≤ H,
      Demon.samplePath config π₁ n₁ p.1.1 p.2 k - p.1.1.2.2 n₁ ≠
        Demon.samplePath config π₂ n₂ p.1.2 p.2 k - p.1.2.2.2 n₂} ≤
      ∫⁻ o, (poissonGreedyLaw μ config 0 {w | (o.1.2, w) ∈ Demon.couplingFailureTest D₁ n₁ H} +
        poissonGreedyLaw μ config 0 {w | (o.2.2, w) ∈ Demon.couplingFailureTest D₂ n₂ H}) ∂σ := by
  let Y₁ := fun p : ((E₁ × Demon.Record d) × (E₂ × Demon.Record d)) × (ℕ → Ω) =>
    Demon.samplePath config π₁ n₁ p.1.1 p.2
  let Y₂ := fun p : ((E₁ × Demon.Record d) × (E₂ × Demon.Record d)) × (ℕ → Ω) =>
    Demon.samplePath config π₂ n₂ p.1.2 p.2
  have hY₁ : Measurable Y₁ := (Demon.measurable_samplePath_joint hc π₁ hD₁ n₁).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hY₂ : Measurable Y₂ := (Demon.measurable_samplePath_joint hc π₂ hD₂ n₂).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hbad : MeasurableSet {p | ∃ k ≤ H,
      Y₁ p k - p.1.1.2.2 n₁ ≠ Y₂ p k - p.1.2.2.2 n₂} := by
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ H
    · simp only [hk, true_and]
      apply MeasurableSet.compl
      apply measurableSet_eq_fun
      · exact (((measurable_pi_apply k).comp hY₁).sub (by fun_prop))
      · exact (((measurable_pi_apply k).comp hY₂).sub (by fun_prop))
    · simp only [hk, false_and, ofPred_false]
      exact MeasurableSet.empty
  rw [Measure.prod_apply hbad]
  apply lintegral_mono
  intro o
  exact hProcess.demon_sample_pair_disagreement_le hc hd π₁ hD₁ n₁ o.1 π₂ hD₂ n₂ o.2 H

end Capacity
