import Capacity.DemonCommonResume

/-! A coupling of two conditional demon continuations using the same fresh
origin Poisson dust. Both marginals are preserved. The probability that their
increments differ is at most the sum of their fresh history/exit errors. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity
namespace Demon

def suffixLaw {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (config : Ω → Configuration d) {D : Set (Space d)}
    (π : Policy d D E) (n : ℕ) (o : E × Record d) : Measure (Path d) :=
  μ.map (fun ω => resampledSuffix π n (o, config ω))

def pairCoupling {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ : Measure Ω) (config : Ω → Configuration d)
    {D₁ D₂ : Set (Space d)} (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (o₁ : E₁ × Record d)
    (π₂ : Policy d D₂ E₂) (n₂ : ℕ) (o₂ : E₂ × Record d) : Measure (Path d × Path d) :=
  μ.map (fun ω => (commonSuffix π₁ n₁ (o₁, config ω),
    commonSuffix π₂ n₂ (o₂, config ω)))

def incrementDisagreement {d : ℕ} (u v : Space d) (H : ℕ) : Set (Path d × Path d) :=
  {p | ∃ k ≤ H, p.1 k - u ≠ p.2 k - v}

theorem measurableSet_incrementDisagreement {d : ℕ} (u v : Space d) (H : ℕ) :
    MeasurableSet (incrementDisagreement u v H) := by
  unfold incrementDisagreement
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ H
  · simp only [hk, true_and]
    have h₁ : Measurable (fun p : Path d × Path d => p.1 k - u) := by fun_prop
    have h₂ : Measurable (fun p : Path d × Path d => p.2 k - v) := by fun_prop
    exact (measurableSet_eq_fun h₁ h₂).compl
  · simp only [hk, false_and, ofPred_false]
    exact MeasurableSet.empty

end Demon

theorem UnitPoissonCountLaw.demon_commonSuffix_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (n : ℕ) (o : E × Demon.Record d) :
    μ.map (fun ω => Demon.commonSuffix π n (o, config ω)) =
      Demon.suffixLaw μ config π n o := by
  have hf : Measurable (fun ω => Demon.commonSuffix π n (o, config ω)) :=
    (Demon.measurable_commonSuffix π hD n).comp (measurable_const.prodMk hc)
  have hg : Measurable (fun q : Configuration d => Demon.resampledSuffix π n (o, q)) :=
    (Demon.measurable_resampledSuffix π hD n).comp (measurable_const.prodMk measurable_id)
  have hgc : Measurable (fun ω => Demon.resampledSuffix π n (o, config ω)) := hg.comp hc
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hf hB, Demon.suffixLaw, Measure.map_apply hgc hB]
  exact hProcess.translated_configuration_event_probability (o.2.2 n) (hB.preimage hg)

theorem UnitPoissonCountLaw.demon_pairCoupling_marginals
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ) (o₁ : E₁ × Demon.Record d)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) (o₂ : E₂ × Demon.Record d) :
    (Demon.pairCoupling μ config π₁ n₁ o₁ π₂ n₂ o₂).map Prod.fst =
        Demon.suffixLaw μ config π₁ n₁ o₁ ∧
    (Demon.pairCoupling μ config π₁ n₁ o₁ π₂ n₂ o₂).map Prod.snd =
        Demon.suffixLaw μ config π₂ n₂ o₂ := by
  have h₁ : Measurable (fun ω => Demon.commonSuffix π₁ n₁ (o₁, config ω)) :=
    (Demon.measurable_commonSuffix π₁ hD₁ n₁).comp (measurable_const.prodMk hc)
  have h₂ : Measurable (fun ω => Demon.commonSuffix π₂ n₂ (o₂, config ω)) :=
    (Demon.measurable_commonSuffix π₂ hD₂ n₂).comp (measurable_const.prodMk hc)
  constructor
  · rw [Demon.pairCoupling, Measure.map_map measurable_fst (h₁.prodMk h₂)]
    exact hProcess.demon_commonSuffix_law hc π₁ hD₁ n₁ o₁
  · rw [Demon.pairCoupling, Measure.map_map measurable_snd (h₁.prodMk h₂)]
    exact hProcess.demon_commonSuffix_law hc π₂ hD₂ n₂ o₂

theorem UnitPoissonCountLaw.demon_pairCoupling_probability
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ) (o₁ : E₁ × Demon.Record d)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) (o₂ : E₂ × Demon.Record d) :
    IsProbabilityMeasure (Demon.pairCoupling μ config π₁ n₁ o₁ π₂ n₂ o₂) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  apply Measure.isProbabilityMeasure_map
  exact (((Demon.measurable_commonSuffix π₁ hD₁ n₁).comp (measurable_const.prodMk hc)).prodMk
    ((Demon.measurable_commonSuffix π₂ hD₂ n₂).comp (measurable_const.prodMk hc))).aemeasurable

theorem UnitPoissonCountLaw.demon_pairCoupling_disagreement_le
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ) (o₁ : E₁ × Demon.Record d)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) (o₂ : E₂ × Demon.Record d)
    (H : ℕ) :
    Demon.pairCoupling μ config π₁ n₁ o₁ π₂ n₂ o₂
        (Demon.incrementDisagreement (o₁.2.2 n₁) (o₂.2.2 n₂) H) ≤
      poissonGreedyLaw μ config 0 {w | (o₁.2, w) ∈ Demon.couplingFailureTest D₁ n₁ H} +
      poissonGreedyLaw μ config 0 {w | (o₂.2, w) ∈ Demon.couplingFailureTest D₂ n₂ H} := by
  let f := fun ω => (Demon.commonSuffix π₁ n₁ (o₁, config ω),
    Demon.commonSuffix π₂ n₂ (o₂, config ω))
  have hf : Measurable f :=
    ((Demon.measurable_commonSuffix π₁ hD₁ n₁).comp (measurable_const.prodMk hc)).prodMk
      ((Demon.measurable_commonSuffix π₂ hD₂ n₂).comp (measurable_const.prodMk hc))
  let A₁ : Set (Path d) := {w | (o₁.2, w) ∈ Demon.couplingFailureTest D₁ n₁ H}
  let A₂ : Set (Path d) := {w | (o₂.2, w) ∈ Demon.couplingFailureTest D₂ n₂ H}
  have hA₁ : MeasurableSet A₁ := (Demon.measurableSet_couplingFailureTest hD₁ n₁ H).preimage
    (measurable_const.prodMk measurable_id)
  have hA₂ : MeasurableSet A₂ := (Demon.measurableSet_couplingFailureTest hD₂ n₂ H).preimage
    (measurable_const.prodMk measurable_id)
  have hlaw₁ : μ {ω | greedyPath (config ω).1 0 ∈ A₁} = poissonGreedyLaw μ config 0 A₁ :=
    (hProcess.greedyPath_hasLaw 0).measure_eq hA₁
  have hlaw₂ : μ {ω | greedyPath (config ω).1 0 ∈ A₂} = poissonGreedyLaw μ config 0 A₂ :=
    (hProcess.greedyPath_hasLaw 0).measure_eq hA₂
  have hsub : f ⁻¹' Demon.incrementDisagreement (o₁.2.2 n₁) (o₂.2.2 n₂) H ≤ᵐ[μ]
      ({ω | greedyPath (config ω).1 0 ∈ A₁} ∪
        {ω | greedyPath (config ω).1 0 ∈ A₂} : Set Ω) := by
    filter_upwards [hProcess.ae_infinite hd] with ω hi
    intro hbad
    by_contra hnone
    have h₁ := Demon.commonSuffix_eq_fresh_of_not_failure π₁ o₁.1 n₁ o₁.2 (config ω) hi H
      (fun h => hnone (Or.inl h))
    have h₂ := Demon.commonSuffix_eq_fresh_of_not_failure π₂ o₂.1 n₂ o₂.2 (config ω) hi H
      (fun h => hnone (Or.inr h))
    obtain ⟨k, hk, hne⟩ := hbad
    apply hne
    change Demon.commonSuffix π₁ n₁ (o₁, config ω) k - o₁.2.2 n₁ =
      Demon.commonSuffix π₂ n₂ (o₂, config ω) k - o₂.2.2 n₂
    rw [h₁ k hk, h₂ k hk]
    abel
  change μ.map f _ ≤ _
  rw [Measure.map_apply hf (Demon.measurableSet_incrementDisagreement _ _ H)]
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans_eq (by rw [hlaw₁, hlaw₂]))

end Capacity
