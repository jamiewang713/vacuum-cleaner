import Capacity.DemonCouplingKernel

/-! Mixing the common-dust coupling over arbitrarily dependent past records
preserves each past-and-future marginal. This is a gluing result at the
specified restart times, not an assertion about repeated joint stopping times. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem kernel_projection_compProd
    {A B C F : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace F]
    (σ : Measure A) [IsFiniteMeasure σ] (κ : Kernel A B) [IsMarkovKernel κ]
    (η : Kernel C F) [IsMarkovKernel η]
    {u : A → C} (hu : Measurable u) {v : B → F} (hv : Measurable v)
    (h : ∀ a, (κ a).map v = η (u a)) :
    (σ ⊗ₘ κ).map (fun p : A × B => (u p.1, v p.2)) = (σ.map u) ⊗ₘ η := by
  have hp : Measurable (fun p : A × B => (u p.1, v p.2)) :=
    (hu.comp measurable_fst).prodMk (hv.comp measurable_snd)
  apply Measure.ext
  intro Q hQ
  rw [Measure.map_apply hp hQ, Measure.compProd_apply (hQ.preimage hp),
    Measure.compProd_apply hQ,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hQ) hu]
  apply lintegral_congr
  intro a
  rw [← h a, Measure.map_apply hv (hQ.preimage measurable_prodMk_left)]
  rfl

theorem UnitPoissonCountLaw.demon_pair_mixture_marginals
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsFiniteMeasure σ] :
    (σ ⊗ₘ Demon.pairKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂).map
        (fun p => (p.1.1, p.2.1)) =
      (σ.map Prod.fst) ⊗ₘ Demon.suffixKernel μ hc π₁ hD₁ n₁ ∧
    (σ ⊗ₘ Demon.pairKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂).map
        (fun p => (p.1.2, p.2.2)) =
      (σ.map Prod.snd) ⊗ₘ Demon.suffixKernel μ hc π₂ hD₂ n₂ := by
  constructor
  · exact kernel_projection_compProd σ _ _ measurable_fst measurable_fst
      (fun o => (hProcess.demon_pairKernel_marginals hc π₁ hD₁ n₁ π₂ hD₂ n₂ o).1)
  · exact kernel_projection_compProd σ _ _ measurable_snd measurable_snd
      (fun o => (hProcess.demon_pairKernel_marginals hc π₁ hD₁ n₁ π₂ hD₂ n₂ o).2)

namespace Demon

def pairHistoryDisagreement {d : ℕ} {E₁ E₂ : Type*} (n₁ n₂ H : ℕ) :
    Set (((E₁ × Record d) × (E₂ × Record d)) × (Path d × Path d)) :=
  {p | p.2 ∈ incrementDisagreement (p.1.1.2.2 n₁) (p.1.2.2.2 n₂) H}

theorem measurableSet_pairHistoryDisagreement {d : ℕ} {E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] (n₁ n₂ H : ℕ) :
    MeasurableSet (pairHistoryDisagreement (d := d) (E₁ := E₁) (E₂ := E₂) n₁ n₂ H) := by
  change MeasurableSet {p : ((E₁ × Record d) × (E₂ × Record d)) × (Path d × Path d) |
    ∃ k ≤ H, p.2.1 k - p.1.1.2.2 n₁ ≠ p.2.2 k - p.1.2.2.2 n₂}
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ H
  · simp only [hk, true_and]
    have h₁ : Measurable (fun p : ((E₁ × Record d) × (E₂ × Record d)) × (Path d × Path d) =>
        p.2.1 k - p.1.1.2.2 n₁) := by fun_prop
    have h₂ : Measurable (fun p : ((E₁ × Record d) × (E₂ × Record d)) × (Path d × Path d) =>
        p.2.2 k - p.1.2.2.2 n₂) := by fun_prop
    exact (measurableSet_eq_fun h₁ h₂).compl
  · simp only [hk, false_and, ofPred_false]
    exact MeasurableSet.empty

end Demon

theorem UnitPoissonCountLaw.demon_pair_mixture_disagreement_le
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsFiniteMeasure σ]
    (H : ℕ) :
    (σ ⊗ₘ Demon.pairKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂)
        (Demon.pairHistoryDisagreement n₁ n₂ H) ≤
      ∫⁻ o, (poissonGreedyLaw μ config 0
          {w | (o.1.2, w) ∈ Demon.couplingFailureTest D₁ n₁ H} +
        poissonGreedyLaw μ config 0
          {w | (o.2.2, w) ∈ Demon.couplingFailureTest D₂ n₂ H}) ∂σ := by
  rw [Measure.compProd_apply (Demon.measurableSet_pairHistoryDisagreement n₁ n₂ H)]
  apply lintegral_mono
  intro o
  exact hProcess.demon_pairCoupling_disagreement_le hc hd π₁ hD₁ n₁ o.1 π₂ hD₂ n₂ o.2 H

/-- Given any coupling of the two observed pasts, the shared-dust continuation
extends it to a coupling with the correct complete suffix law for each demon. -/
theorem UnitPoissonCountLaw.demon_pair_mixture_actual_marginals
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν₁ : Measure E₁) [IsProbabilityMeasure ν₁] (ν₂ : Measure E₂) [IsProbabilityMeasure ν₂]
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (start₁ : Space d) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (start₂ : Space d) (n₂ : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsFiniteMeasure σ]
    (hσ₁ : σ.map Prod.fst = (ν₁.prod μ).map (Demon.observation config π₁ start₁ n₁))
    (hσ₂ : σ.map Prod.snd = (ν₂.prod μ).map (Demon.observation config π₂ start₂ n₂)) :
    (σ ⊗ₘ Demon.pairKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂).map
        (fun p => (p.1.1, p.2.1)) =
      (ν₁.prod μ).map (fun p : E₁ × Ω =>
        (Demon.observation config π₁ start₁ n₁ p,
          fun k => Demon.path (config p.2).1 π₁ p.1 start₁ (n₁ + k))) ∧
    (σ ⊗ₘ Demon.pairKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂).map
        (fun p => (p.1.2, p.2.2)) =
      (ν₂.prod μ).map (fun p : E₂ × Ω =>
        (Demon.observation config π₂ start₂ n₂ p,
          fun k => Demon.path (config p.2).1 π₂ p.1 start₂ (n₂ + k))) := by
  have h := hProcess.demon_pair_mixture_marginals hc π₁ hD₁ n₁ π₂ hD₂ n₂ σ
  rw [hσ₁, hσ₂] at h
  exact ⟨h.1.trans (hProcess.demon_suffix_kernel_law hc hd ν₁ π₁ hD₁ start₁ n₁).symm,
    h.2.trans (hProcess.demon_suffix_kernel_law hc hd ν₂ π₂ hD₂ start₂ n₂).symm⟩

end Capacity
