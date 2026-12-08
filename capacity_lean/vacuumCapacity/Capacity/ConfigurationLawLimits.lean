import Capacity.SelectedFreshRegionLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Passing configuration laws to limits using finite vectors of bounded-window
counts. Local finiteness supplies eventual equality in the application below. -/

noncomputable section

open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical Topology

namespace Capacity

theorem configuration_map_eq_of_countVectors {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → Configuration d} {Y : Ω' → Configuration d}
    (hX : Measurable X) (hY : Measurable Y)
    (hcounts : ∀ s : Finset (PoissonWindow d),
      μ.map (fun ω => fun E : s => configurationCount E.1 (X ω)) =
        ν.map (fun ω => fun E : s => configurationCount E.1 (Y ω))) :
    μ.map X = ν.map Y := by
  let P := fun s : Finset (PoissonWindow d) =>
    μ.map (fun ω => fun E : s => configurationCount E.1 (X ω))
  let (s : Finset (PoissonWindow d)) : IsFiniteMeasure (P s) :=
    Measure.isFiniteMeasure_map μ _
  have hproj : IsProjectiveLimit ((μ.map X).map configurationCountProcess) P := by
    intro s
    rw [Measure.map_map s.measurable_restrict measurable_configurationCountProcess,
      Measure.map_map (s.measurable_restrict.comp measurable_configurationCountProcess) hX]
    rfl
  have hproj' : IsProjectiveLimit ((ν.map Y).map configurationCountProcess) P := by
    intro s
    rw [Measure.map_map s.measurable_restrict measurable_configurationCountProcess,
      Measure.map_map (s.measurable_restrict.comp measurable_configurationCountProcess) hY]
    exact (hcounts s).symm
  have heq := hproj.unique hproj'
  apply Measure.ext
  intro C hC
  change MeasurableSet[configurationMeasurableSpace d] C at hC
  rw [configurationMeasurableSpace_eq_comap] at hC
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hC
  rw [← Measure.map_apply measurable_configurationCountProcess hD, heq,
    Measure.map_apply measurable_configurationCountProcess hD]

theorem tendsto_measure_of_eventually_membership {Ω J : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {l : Filter J} [l.IsCountablyGenerated] {S : J → Set Ω} {A : Set Ω}
    (hS : ∀ i, MeasurableSet (S i)) (hA : MeasurableSet A)
    (heq : ∀ ω, ∀ᶠ i in l, ω ∈ S i ↔ ω ∈ A) :
    Tendsto (fun i => μ (S i)) l (𝓝 (μ A)) := by
  have hlim := tendsto_lintegral_filter_of_dominated_convergence
    (μ := μ) (F := fun i => (S i).indicator (fun _ => (1 : ℝ≥0∞)))
    (f := A.indicator (fun _ => (1 : ℝ≥0∞))) (fun _ => (1 : ℝ≥0∞))
    (Eventually.of_forall (fun i => measurable_const.indicator (hS i)))
    (Eventually.of_forall (fun i => Eventually.of_forall (fun ω => by
      by_cases hω : ω ∈ S i <;> simp [hω])))
    (by simp only [lintegral_const, one_mul]; exact measure_ne_top μ univ)
    (Eventually.of_forall (fun ω => tendsto_const_nhds.congr'
      ((heq ω).mono (fun i hi => by simp only [Set.indicator, hi]))))
  simpa only [lintegral_indicator_const, hS, hA, one_mul] using hlim

def pathExteriorConfiguration {d : ℕ} (n : ℕ) (v : Path d) (q : Configuration d) :
    Configuration d := restrictConfiguration (closure (pathHistory v n))ᶜ q

theorem measurable_pathExteriorConfiguration {d : ℕ} (n : ℕ) :
    Measurable (fun p : Path d × Configuration d => pathExteriorConfiguration n p.1 p.2) := by
  apply (measurable_configuration_iff _).mpr
  intro E
  have hm (t : FreshWindowIndex d) : Measurable (fun p : Path d × Configuration d =>
      configurationCount E (restrictConfiguration (prefixFreshRegion t n p.1).1 p.2)) :=
    (measurable_configurationCount E).comp (measurable_selected_restriction freshCandidateWindow
      ((measurable_prefixFreshChoice t n).comp measurable_fst) measurable_snd)
  apply measurable_of_tendsto_metrizable' (atTop : Filter (FreshWindowIndex d)) hm
  apply tendsto_pi_nhds.mpr
  intro p
  exact tendsto_const_nhds.congr'
    ((eventually_count_prefixFreshRegion n p.1 p.2 E).mono (fun t ht => ht.symm))

theorem eventually_countVector_prefixFreshRegion {d : ℕ} {ι : Type*} [Fintype ι]
    (n : ℕ) (v : Path d) (q : Configuration d) (E : ι → PoissonWindow d) :
    ∀ᶠ t : FreshWindowIndex d in atTop,
      (fun i => configurationCount (E i) (restrictConfiguration (prefixFreshRegion t n v).1 q)) =
        (fun i => configurationCount (E i) (pathExteriorConfiguration n v q)) := by
  have h : ∀ᶠ t : FreshWindowIndex d in atTop, ∀ i,
      configurationCount (E i) (restrictConfiguration (prefixFreshRegion t n v).1 q) =
        configurationCount (E i) (pathExteriorConfiguration n v q) :=
    eventually_all.mpr (fun i => eventually_count_prefixFreshRegion n v q (E i))
  exact h.mono (fun t ht => funext ht)

end Capacity
