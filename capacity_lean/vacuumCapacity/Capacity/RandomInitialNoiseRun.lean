import Capacity.IndependentNoiseRun

/-! Independent search streams can resume a random saved state. The initial
state may be a measurable projection of a larger joint saved history. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem noiseRun_mixture_next_joint_law
    {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    (σ : Measure A) [IsFiniteMeasure σ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → B × Ω → B) (hf : ∀ n, Measurable (f n)) {u : A → B} (hu : Measurable u) (n : ℕ) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun p : A × (ℕ → Ω) => (noiseRun f (u p.1) p.2 n, p.2 n)) =
      ((σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (fun p : A × (ℕ → Ω) => noiseRun f (u p.1) p.2 n)).prod μ := by
  have hstate : Measurable (fun p : A × (ℕ → Ω) => noiseRun f (u p.1) p.2 n) :=
    (measurable_noiseRun_joint f hf n).comp ((hu.comp measurable_fst).prodMk measurable_snd)
  have hpair : Measurable (fun p : A × (ℕ → Ω) => (noiseRun f (u p.1) p.2 n, p.2 n)) :=
    hstate.prodMk ((measurable_pi_apply n).comp measurable_snd)
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.map_apply hpair (hS.prod hT), Measure.prod_prod,
    Measure.map_apply hstate hS, Measure.prod_apply ((hS.prod hT).preimage hpair),
    Measure.prod_apply (hS.preimage hstate),
    ← lintegral_mul_const' (μ T) _ (measure_ne_top μ T)]
  apply lintegral_congr
  intro a
  have h := congrArg (fun ρ : Measure (B × Ω) => ρ (S ×ˢ T))
    (noiseRun_next_joint_law μ f hf (u a) n)
  rw [Measure.map_apply ((measurable_noiseRun f hf (u a) n).prodMk (measurable_pi_apply n))
    (hS.prod hT), Measure.prod_prod, Measure.map_apply (measurable_noiseRun f hf (u a) n) hS] at h
  exact h

theorem noiseRun_mixture_marginal
    {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    (σ : Measure A) [IsProbabilityMeasure σ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → B × Ω → B) (hf : ∀ n, Measurable (f n)) {u : A → B} (hu : Measurable u) (n : ℕ) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun p : A × (ℕ → Ω) => noiseRun f (u p.1) p.2 n) =
      kernelEvolution (σ.map u) (fun k => randomizedKernel μ (f k) (hf k)) n := by
  have : IsProbabilityMeasure (σ.map u) := Measure.isProbabilityMeasure_map hu.aemeasurable
  induction n with
  | zero =>
      change (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map (u ∘ Prod.fst) = σ.map u
      rw [← Measure.map_map hu measurable_fst]
      simp
  | succ n ih =>
      have hstate : Measurable (fun p : A × (ℕ → Ω) => noiseRun f (u p.1) p.2 n) :=
        (measurable_noiseRun_joint f hf n).comp ((hu.comp measurable_fst).prodMk measurable_snd)
      have hpair : Measurable (fun p : B × Ω => (p.1, f n p)) := measurable_fst.prodMk (hf n)
      rw [kernelEvolution, randomizedKernel_prod_law, Measure.map_map measurable_snd hpair, ← ih]
      calc
        _ = ((σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
            (fun p : A × (ℕ → Ω) => (noiseRun f (u p.1) p.2 n, p.2 n))).map (f n) :=
          (Measure.map_map (hf n) (hstate.prodMk ((measurable_pi_apply n).comp measurable_snd))).symm
        _ = _ := by rw [noiseRun_mixture_next_joint_law σ μ f hf hu n]; rfl

end Capacity
