import Capacity.DemonPairStep

/-! Sequential coupling with conditional marginal transitions. At every
completed search the coupling may depend on both full observed histories.
All finite-history marginals remain those of the original fixed-PPP demons.
This does not identify a multi-search success probability with that of the
static common-environment suffix coupling. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

def kernelEvolution {A : Type*} [MeasurableSpace A]
    (σ : Measure A) (κ : ℕ → Kernel A A) : ℕ → Measure A
  | 0 => σ
  | n + 1 => ((kernelEvolution σ κ n) ⊗ₘ κ n).map Prod.snd

instance kernelEvolution_probability {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (κ : ℕ → Kernel A A)
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) : IsProbabilityMeasure (kernelEvolution σ κ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure σ)
  | succ n ih =>
      have := ih
      exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

theorem kernelEvolution_projection {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (σ : Measure A) [IsProbabilityMeasure σ] (κ : ℕ → Kernel A A)
    [∀ n, IsMarkovKernel (κ n)] (η : ℕ → Kernel B B) [∀ n, IsMarkovKernel (η n)]
    {u : A → B} (hu : Measurable u)
    (h : ∀ n a, (κ n a).map u = η n (u a)) (n : ℕ) :
    (kernelEvolution σ κ n).map u = kernelEvolution (σ.map u) η n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hproj := kernel_projection_compProd (kernelEvolution σ κ n) (κ n) (η n) hu hu (h n)
      have hm := congrArg (fun ρ : Measure (B × B) => ρ.map Prod.snd) hproj
      have hp : Measurable (fun p : A × A => (u p.1, u p.2)) :=
        (hu.comp measurable_fst).prodMk (hu.comp measurable_snd)
      rw [Measure.map_map measurable_snd hp] at hm
      rw [kernelEvolution, Measure.map_map hu measurable_snd]
      exact hm.trans (by rw [ih]; rfl)

/-- Testing the next coordinate on an event of the full joint past uses the
single-coordinate transition, even when the event depends on both histories. -/
theorem kernel_next_on_past_event {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (σ : Measure A) [IsFiniteMeasure σ] (κ : Kernel A A) [IsMarkovKernel κ]
    (η : Kernel B B) [IsMarkovKernel η] {u : A → B} (hu : Measurable u)
    (h : ∀ a, (κ a).map u = η (u a))
    {P : Set A} (hP : MeasurableSet P) {Q : Set B} (hQ : MeasurableSet Q) :
    (σ ⊗ₘ κ) (P ×ˢ (u ⁻¹' Q)) = ∫⁻ a in P, η (u a) Q ∂σ := by
  rw [Measure.compProd_apply_prod hP (hQ.preimage hu)]
  apply setLIntegral_congr_fun hP
  intro a ha
  change κ a (u ⁻¹' Q) = η (u a) Q
  rw [← h a, Measure.map_apply hu hQ]

theorem UnitPoissonCountLaw.demon_step_evolution_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n k : ℕ) :
    kernelEvolution ((ν.prod μ).map (Demon.observation config π start n))
      (fun j => Demon.stepKernel μ hc π hD (n + j)) k =
        (ν.prod μ).map (Demon.observation config π start (n + k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [kernelEvolution, ih, Nat.add_succ]
      exact hProcess.demon_step_kernel_marginal hc hd ν π hD start (n + k)

/-- Any sequence of joint-past transition couplings with these marginal
identities preserves both complete observed-record laws at every finite time. -/
theorem UnitPoissonCountLaw.demon_sequential_marginals
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν₁ : Measure E₁) [IsProbabilityMeasure ν₁] (ν₂ : Measure E₂) [IsProbabilityMeasure ν₂]
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (start₁ : Space d) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (start₂ : Space d) (n₂ : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsProbabilityMeasure σ]
    (hσ₁ : σ.map Prod.fst = (ν₁.prod μ).map (Demon.observation config π₁ start₁ n₁))
    (hσ₂ : σ.map Prod.snd = (ν₂.prod μ).map (Demon.observation config π₂ start₂ n₂))
    (Γ : ℕ → Kernel ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))
      ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [∀ j, IsMarkovKernel (Γ j)]
    (hΓ : ∀ j o,
      (Γ j o).map Prod.fst = Demon.stepKernel μ hc π₁ hD₁ (n₁ + j) o.1 ∧
      (Γ j o).map Prod.snd = Demon.stepKernel μ hc π₂ hD₂ (n₂ + j) o.2)
    (k : ℕ) :
    (kernelEvolution σ Γ k).map Prod.fst =
      (ν₁.prod μ).map (Demon.observation config π₁ start₁ (n₁ + k)) ∧
    (kernelEvolution σ Γ k).map Prod.snd =
      (ν₂.prod μ).map (Demon.observation config π₂ start₂ (n₂ + k)) := by
  constructor
  · rw [kernelEvolution_projection σ Γ
      (fun j => Demon.stepKernel μ hc π₁ hD₁ (n₁ + j)) measurable_fst
        (fun j o => (hΓ j o).1), hσ₁]
    exact hProcess.demon_step_evolution_law hc hd ν₁ π₁ hD₁ start₁ n₁ k
  · rw [kernelEvolution_projection σ Γ
      (fun j => Demon.stepKernel μ hc π₂ hD₂ (n₂ + j)) measurable_snd
        (fun j o => (hΓ j o).2), hσ₂]
    exact hProcess.demon_step_evolution_law hc hd ν₂ π₂ hD₂ start₂ n₂ k

namespace Demon

def switchedStepKernel {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ)
    {S : Set ((E₁ × Record d) × (E₂ × Record d))} (hS : MeasurableSet S) :
    Kernel ((E₁ × Record d) × (E₂ × Record d)) ((E₁ × Record d) × (E₂ × Record d)) :=
  Kernel.piecewise hS (pairStepKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂)
    (independentPairKernel (stepKernel μ hc π₁ hD₁ n₁) (stepKernel μ hc π₂ hD₂ n₂))

instance switchedStepKernel_isMarkov {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ)
    {S : Set ((E₁ × Record d) × (E₂ × Record d))} (hS : MeasurableSet S) :
    IsMarkovKernel (switchedStepKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂ hS) := by
  unfold switchedStepKernel
  infer_instance

end Demon

theorem UnitPoissonCountLaw.demon_switchedStepKernel_marginals
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ)
    {S : Set ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))} (hS : MeasurableSet S)
    (o : (E₁ × Demon.Record d) × (E₂ × Demon.Record d)) :
    (Demon.switchedStepKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂ hS o).map Prod.fst =
      Demon.stepKernel μ hc π₁ hD₁ n₁ o.1 ∧
    (Demon.switchedStepKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂ hS o).map Prod.snd =
      Demon.stepKernel μ hc π₂ hD₂ n₂ o.2 :=
  piecewisePairKernel_marginals _ _ _ _ hS
    (hProcess.demon_pairStepKernel_marginals hc π₁ hD₁ n₁ π₂ hD₂ n₂)
    (independentPairKernel_marginals _ _) o

end Capacity
