import Capacity.GreedyMeasurability
import Capacity.ExplorationGeometry
import Mathlib.MeasureTheory.Measure.Prod

/-! Joint measurability of membership in the random swept history, and measurability of
its local volume. These statements concern the actual recursively constructed path.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem measurableSet_mem_visited {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hconfig : Measurable config)
    {start : Ω → Space d} (hstart : Measurable start) (n : ℕ) :
    MeasurableSet {p : Ω × Space d | p.2 ∈ (walkState (config p.1).1 (start p.1) n).2} := by
  classical
  have heq : {p : Ω × Space d | p.2 ∈ (walkState (config p.1).1 (start p.1) n).2} =
      ⋃ k ∈ Finset.range (n + 1),
        {p : Ω × Space d | greedyPath (config p.1).1 (start p.1) k = p.2} := by
    ext p
    simp only [visited_eq_path_image, Finset.mem_image, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [heq]
  exact (Finset.range (n + 1)).measurableSet_biUnion (fun k _ =>
    measurableSet_eq_fun ((measurable_greedyPath_eval hconfig hstart k).comp measurable_fst)
      measurable_snd)

theorem measurableSet_mem_sweptHistory {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hconfig : Measurable config)
    {start : Ω → Space d} (hstart : Measurable start) (n : ℕ) :
    MeasurableSet {p : Ω × Space d | p.2 ∈ sweptHistory (config p.1).1 (start p.1) n} := by
  have hballs : MeasurableSet (⋃ k ∈ Finset.range n, {p : Ω × Space d |
      p.2 ∈ stepBall (config p.1).1 (start p.1) k}) := by
    exact (Finset.range n).measurableSet_biUnion (fun k _ =>
      measurableSet_lt
        (measurable_snd.dist ((measurable_greedyPath_eval hconfig hstart k).comp measurable_fst))
        (((measurable_greedyPath_eval hconfig hstart k).comp measurable_fst).dist
          ((measurable_greedyPath_eval hconfig hstart (k + 1)).comp measurable_fst)))
  convert (measurableSet_mem_visited hconfig hstart n).union hballs using 1
  ext p
  simp only [sweptHistory, mem_ofPred_eq, mem_union, mem_iUnion, exists_prop, Finset.mem_coe]

theorem measurable_local_sweptHistory_volume {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hconfig : Measurable config)
    {start : Ω → Space d} (hstart : Measurable start) (n : ℕ)
    {E : Set (Space d)} (hE : MeasurableSet E) :
    Measurable (fun ω => volume (sweptHistory (config ω).1 (start ω) n ∩ E)) := by
  have hgraph : MeasurableSet {p : Ω × Space d |
      p.2 ∈ sweptHistory (config p.1).1 (start p.1) n ∧ p.2 ∈ E} :=
    (measurableSet_mem_sweptHistory hconfig hstart n).inter (hE.preimage measurable_snd)
  exact measurable_measure_prodMk_left (ν := volume) hgraph

theorem UnitPoissonCountLaw.local_sweptHistory_volume_aemeasurable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (start : Space d) (n : ℕ)
    {E : Set (Space d)} (hE : MeasurableSet E) :
    AEMeasurable (fun ω => volume (sweptHistory (config ω).1 start n ∩ E)) μ := by
  have hm : @Measurable Ω ℝ≥0∞
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) _
      (fun ω => volume (sweptHistory (config ω).1 start n ∩ E)) :=
    @measurable_local_sweptHistory_volume d Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ)))
      config hProcess.configuration_measurable_completion (fun _ => start) measurable_const n E hE
  have hn : NullMeasurable (fun ω => volume (sweptHistory (config ω).1 start n ∩ E)) μ := hm
  exact hn.aemeasurable

end Capacity
