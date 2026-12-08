import Capacity.DemonSampledError

/-! The sequential reference increments are independent of any saved past.
The sequential disagreement estimate can therefore be integrated over a
random saved history, including a restriction to a known past event. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

def referenceSample {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D : Set (Space d)) (p : Space d × (ℕ → Ω)) : Path d :=
  samplePath config (stay D Unit) 0 (initialObservation () p.1) p.2

theorem measurable_referenceSample {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config)
    {D : Set (Space d)} (hD : MeasurableSet D) : Measurable (referenceSample config D) := by
  have hi : Measurable (fun p : Space d × (ℕ → Ω) => initialObservation () p.1) := by
    unfold initialObservation
    exact measurable_const.prodMk (measurable_const.prodMk
      (measurable_pi_lambda _ (fun _ => measurable_fst)))
  exact (measurable_samplePath_joint hc (stay D Unit) hD 0).comp (hi.prodMk measurable_snd)

def referenceIncrementSample {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D : Set (Space d)) (p : Space d × (ℕ → Ω)) : Path d :=
  fun k => referenceSample config D p k - p.1

theorem measurable_referenceIncrementSample {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config)
    {D : Set (Space d)} (hD : MeasurableSet D) : Measurable (referenceIncrementSample config D) :=
  measurable_pi_lambda _ (fun k =>
    ((measurable_pi_apply k).comp (measurable_referenceSample hc hD)).sub measurable_fst)

end Demon

theorem UnitPoissonCountLaw.demon_sample_reference_product_law
    {d : ℕ} {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D)
    (σ : Measure A) [IsFiniteMeasure σ] {u : A → Space d} (hu : Measurable u) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun p : A × (ℕ → Ω) => (p.1, Demon.referenceIncrementSample config D (u p.1, p.2))) =
      σ.prod (poissonGreedyLaw μ config 0) := by
  have : IsProbabilityMeasure (poissonGreedyLaw μ config 0) := hProcess.greedyLaw_isProbabilityMeasure 0
  let f := fun p : A × (ℕ → Ω) => (p.1, Demon.referenceIncrementSample config D (u p.1, p.2))
  have hf : Measurable f := measurable_fst.prodMk
    ((Demon.measurable_referenceIncrementSample hc hD).comp
      ((hu.comp measurable_fst).prodMk measurable_snd))
  apply Measure.ext_prod
  intro P B hP hB
  rw [Measure.map_apply hf (hP.prod hB), Measure.prod_prod,
    Measure.prod_apply ((hP.prod hB).preimage hf)]
  have hinner (a : A) : (Measure.infinitePi (fun _ : ℕ => μ)) {ω | f (a, ω) ∈ P ×ˢ B} =
      P.indicator (fun _ => poissonGreedyLaw μ config 0 B) a := by
    by_cases ha : a ∈ P
    · simp only [f, mem_prod, ha, true_and, indicator_of_mem ha]
      have hZ : Measurable (fun ω : ℕ → Ω => Demon.referenceIncrementSample config D (u a, ω)) :=
        (Demon.measurable_referenceIncrementSample hc hD).comp measurable_prodMk_left
      have h := congrArg (fun ρ : Measure (Path d) => ρ B)
        (hProcess.demon_sample_reference_increment_law hc hd hD (u a))
      change ((Measure.infinitePi (fun _ : ℕ => μ)).map
        (fun ω => Demon.referenceIncrementSample config D (u a, ω))) B = _ at h
      rw [Measure.map_apply hZ hB] at h
      exact h
    · simp [f, ha]
  calc
    _ = ∫⁻ a, P.indicator (fun _ => poissonGreedyLaw μ config 0 B) a ∂σ := lintegral_congr hinner
    _ = _ := by rw [lintegral_indicator_const hP, mul_comm]

theorem UnitPoissonCountLaw.demon_sample_disagreement_mixture_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D) (n H : ℕ)
    (σ : Measure (E × Demon.Record d)) [IsFiniteMeasure σ] :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) {p | ∃ k ≤ H,
      Demon.samplePath config π n p.1 p.2 k ≠
        Demon.referenceSample config D (p.1.2.2 n, p.2) k} ≤
      ∫⁻ o, poissonGreedyLaw μ config 0 {w | (o.2, w) ∈ Demon.couplingFailureTest D n H} ∂σ := by
  let Y := fun p : (E × Demon.Record d) × (ℕ → Ω) => Demon.samplePath config π n p.1 p.2
  let V := fun p : (E × Demon.Record d) × (ℕ → Ω) =>
    Demon.referenceSample config D (p.1.2.2 n, p.2)
  have hY : Measurable Y := Demon.measurable_samplePath_joint hc π hD n
  have hu : Measurable (fun p : (E × Demon.Record d) × (ℕ → Ω) => p.1.2.2 n) := by fun_prop
  have hV : Measurable V := (Demon.measurable_referenceSample hc hD).comp (hu.prodMk measurable_snd)
  have hbad : MeasurableSet {p | ∃ k ≤ H, Y p k ≠ V p k} := by
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ H
    · simp only [hk, true_and]
      exact (measurableSet_eq_fun ((measurable_pi_apply k).comp hY)
        ((measurable_pi_apply k).comp hV)).compl
    · simp only [hk, false_and, ofPred_false]
      exact MeasurableSet.empty
  rw [Measure.prod_apply hbad]
  apply lintegral_mono
  intro o
  exact hProcess.demon_sample_disagreement_le hc hd π hD n o H

end Capacity
