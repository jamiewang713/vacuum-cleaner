import Capacity.DemonMeasurability
import Capacity.PoissonTranslation
import Mathlib.MeasureTheory.Constructions.Pi

/-! Joint measurability and independence under a past-dependent translation
of a fresh Poisson configuration. The translation may have unbounded range. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Classical

namespace Capacity

theorem measurable_joint_translateConfiguration {d : ℕ} :
    Measurable (fun p : Space d × Configuration d => translateConfiguration p.1 p.2) := by
  apply (measurable_configuration_iff _).mpr
  intro F
  let W : ℕ → PoissonWindow d := fun k =>
    ⟨closedBall 0 (k : ℝ), isClosed_closedBall.measurableSet, isBounded_closedBall⟩
  let a := fun p : Space d × Configuration d => (fun z => p.1 + z) ⁻¹' F.1
  let f := fun k : ℕ => fun p : Space d × Configuration d =>
    configurationCount (W k) (restrictConfiguration (a p) p.2)
  have ha : MeasurableSet {p : (Space d × Configuration d) × Space d | p.2 ∈ a p.1} :=
    F.2.1.preimage ((measurable_fst.comp measurable_fst).add measurable_snd)
  have hf (k : ℕ) : Measurable (f k) :=
    (measurable_configurationCount (W k)).comp
      (measurable_moving_restrictConfiguration measurable_snd ha)
  apply measurable_of_tendsto_metrizable' (atTop : Filter ℕ) hf
  apply tendsto_pi_nhds.mpr
  intro p
  obtain ⟨R, hR⟩ := (translatedWindowPreimage p.1 F).2.2.subset_closedBall (0 : Space d)
  obtain ⟨N, hN⟩ := exists_nat_ge R
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with k hk
  have hsub : a p ⊆ (W k).1 :=
    hR.trans (closedBall_subset_closedBall (hN.trans (by exact_mod_cast hk)))
  rw [configurationCount_translate]
  change (p.2.1 ∩ a p).ncard = ((p.2.1 ∩ a p) ∩ (W k).1).ncard
  rw [inter_eq_left.mpr (inter_subset_right.trans hsub)]

theorem UnitPoissonCountLaw.translated_configuration_product_law
    {d : ℕ} {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (σ : Measure A) [IsFiniteMeasure σ] {u : A → Space d} (hu : Measurable u) :
    (σ.prod (μ.map config)).map
      (fun p : A × Configuration d => (p.1, translateConfiguration (u p.1) p.2)) =
        σ.prod (μ.map config) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let f := fun p : A × Configuration d => (p.1, translateConfiguration (u p.1) p.2)
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_joint_translateConfiguration.comp ((hu.comp measurable_fst).prodMk measurable_snd))
  apply Measure.ext_prod
  intro P B hP hB
  rw [Measure.map_apply hf (hP.prod hB), Measure.prod_prod,
    Measure.prod_apply ((hP.prod hB).preimage hf)]
  have hinner (a : A) : (μ.map config) {q | f (a, q) ∈ P ×ˢ B} =
      P.indicator (fun _ => (μ.map config) B) a := by
    by_cases ha : a ∈ P
    · simp only [f, mem_prod, ha, true_and, indicator_of_mem ha]
      have hset : MeasurableSet {q : Configuration d | translateConfiguration (u a) q ∈ B} :=
        hB.preimage (measurable_translateConfiguration (u a))
      rw [Measure.map_apply hc hset, Measure.map_apply hc hB]
      exact hProcess.translated_configuration_event_probability (u a) hB
    · simp [f, ha]
  calc
    _ = ∫⁻ a, P.indicator (fun _ => (μ.map config) B) a ∂σ := lintegral_congr hinner
    _ = _ := by rw [lintegral_indicator_const hP, mul_comm]

theorem UnitPoissonCountLaw.translated_configuration_sample_law
    {d : ℕ} {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (σ : Measure A) [IsFiniteMeasure σ] {u : A → Space d} (hu : Measurable u) :
    (σ.prod μ).map (fun p : A × Ω => (p.1, translateConfiguration (u p.1) (config p.2))) =
      (σ.prod μ).map (fun p : A × Ω => (p.1, config p.2)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let X := fun p : A × Ω => (p.1, config p.2)
  let F := fun p : A × Configuration d => (p.1, translateConfiguration (u p.1) p.2)
  have hX : Measurable X := measurable_fst.prodMk (hc.comp measurable_snd)
  have hF : Measurable F := measurable_fst.prodMk
    (measurable_joint_translateConfiguration.comp ((hu.comp measurable_fst).prodMk measurable_snd))
  have hprod : (σ.prod μ).map X = σ.prod (μ.map config) := by
    have h := (Measure.map_prod_map σ μ measurable_id hc).symm
    rw [Measure.map_id] at h
    exact h
  have hcomp : (fun p : A × Ω => (p.1, translateConfiguration (u p.1) (config p.2))) =
      F ∘ X := rfl
  rw [hcomp, ← Measure.map_map hF hX, hprod]
  exact hProcess.translated_configuration_product_law hc σ hu

end Capacity
