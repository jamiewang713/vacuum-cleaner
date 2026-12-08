import Capacity.PoissonInfinitude
import Capacity.RelaxedPoissonVoid

/-! The exact radius tail of the first greedy Poisson jump, derived from the model.
This has no exploration-independence premise. The corresponding exact conditional
fresh-volume law at later steps is now derived in ConditionalJumpLaw. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace Capacity

theorem nearestUnvisited_radius_iff_void {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (u : Space d) (visited : Finset (Space d)) (ρ : ℝ) :
    ρ ≤ dist u (nearestUnvisited S u visited) ↔
      Disjoint S (ball u ρ \ (visited : Set (Space d))) := by
  have hn := nearestUnvisited_spec hlocal hinfinite u visited
  constructor
  · intro hρ
    refine Set.disjoint_left.mpr ?_
    intro z hzS hz
    have hmin := hn.2 z ⟨hzS, hz.2⟩
    have hzρ : dist u z < ρ := by simpa [mem_ball, dist_comm] using hz.1
    linarith
  · intro hvoid
    by_contra hρ
    apply Set.disjoint_left.mp hvoid hn.1.1
    exact ⟨by simpa [mem_ball, dist_comm] using lt_of_not_ge hρ, hn.1.2⟩

theorem UnitPoissonCountLaw.nearestUnvisited_radius_event_nullMeasurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (u : Space d) (visited : Finset (Space d)) (ρ : ℝ) :
    NullMeasurableSet {ω | ρ ≤ dist u (nearestUnvisited (config ω).1 u visited)} μ := by
  let F := freshBallWindow (visited : Set (Space d)) visited.finite_toSet.measurableSet u ρ
  have heq : {ω | ρ ≤ dist u (nearestUnvisited (config ω).1 u visited)} =ᵐ[μ]
      {ω | configurationCount F (config ω) = 0} := by
    filter_upwards [hProcess.ae_infinite hd] with ω hinfinite
    exact propext ((nearestUnvisited_radius_iff_void (config ω).2 hinfinite u visited ρ).trans
      (configurationCount_eq_zero_iff F (config ω)).symm)
  have hnull : NullMeasurableSet {ω | configurationCount F (config ω) = 0} μ :=
    (hProcess.count_law F).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
  exact hnull.congr heq.symm

theorem UnitPoissonCountLaw.nearestUnvisited_distance_aemeasurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (u : Space d) (visited : Finset (Space d)) :
    AEMeasurable (fun ω => dist u (nearestUnvisited (config ω).1 u visited)) μ := by
  have hm : Measurable (fun ω : NullMeasurableSpace Ω μ =>
      dist u (nearestUnvisited (config ω).1 u visited)) := by
    apply measurable_of_Ici
    intro ρ
    exact hProcess.nearestUnvisited_radius_event_nullMeasurable hd u visited ρ
  have hnull : NullMeasurable (fun ω => dist u (nearestUnvisited (config ω).1 u visited)) μ := hm
  exact hnull.aemeasurable

theorem UnitPoissonCountLaw.nearestUnvisited_radius_tail {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (u : Space d) (visited : Finset (Space d)) (ρ : ℝ) :
    μ {ω | ρ ≤ dist u (nearestUnvisited (config ω).1 u visited)} =
      ENNReal.ofReal (Real.exp (-(volume (ball u ρ)).toReal)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hset : {ω | ρ ≤ dist u (nearestUnvisited (config ω).1 u visited)} =ᵐ[μ]
      {ω | Disjoint (config ω).1 (ball u ρ \ (visited : Set (Space d)))} := by
    filter_upwards [hProcess.ae_infinite hd] with ω hinfinite
    exact propext (nearestUnvisited_radius_iff_void (config ω).2 hinfinite u visited ρ)
  rw [measure_congr hset]
  have hvoid := hProcess.void_probability
    (freshBallWindow (visited : Set (Space d)) visited.finite_toSet.measurableSet u ρ)
  change μ {ω | Disjoint (config ω).1 (ball u ρ \ (visited : Set (Space d)))} =
    ENNReal.ofReal (Real.exp (-(volume (ball u ρ \ (visited : Set (Space d)))).toReal)) at hvoid
  rw [hvoid, measure_sdiff_null (visited.measure_zero volume)]

theorem UnitPoissonCountLaw.first_greedy_jump_tail {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (u : Space d) (ρ : ℝ) :
    μ {ω | ρ ≤ dist u (greedyPath (config ω).1 u 1)} =
      ENNReal.ofReal (Real.exp (-(volume (ball u ρ)).toReal)) := by
  classical
  exact hProcess.nearestUnvisited_radius_tail hd u {u} ρ

end Capacity
