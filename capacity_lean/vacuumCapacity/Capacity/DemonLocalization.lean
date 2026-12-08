import Capacity.DemonCoupling
import Capacity.InteriorProjection

/-! Localization of the ordinary fresh cleaner to any ball. The witness is
the deterministic stay demon, which searches at its current exterior endpoint.
On the same configuration the entire path and swept history agree, hence so
do the visit clocks, interior projections, and histories at interior visits.
Exterior searches are omitted only from the observation clock. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

/-- An explicit same-configuration coupling, including the interior trace
and the full original swept history at each retained visit. -/
structure InteriorLocalization {d : ℕ} {D : Set (Space d)} {E : Type*}
    [MeasurableSpace E] (S : Set (Space d)) (π : Policy d D E) (e : E)
    (start : Space d) : Prop where
  path_eq : path S π e start = greedyPath S start
  swept_eq : swept S π e start = pathHistory (greedyPath S start)
  visitTimes_eq : interiorVisitTime D (path S π e start) =
    interiorVisitTime D (greedyPath S start)
  projection_eq : interiorProjection D (path S π e start) =
    interiorProjection D (greedyPath S start)
  observation_eq : interiorObservation D (path S π e start) (swept S π e start) =
    interiorObservation D (greedyPath S start) (pathHistory (greedyPath S start))

theorem stay_interior_localization {d : ℕ} {D : Set (Space d)}
    {E : Type*} [MeasurableSpace E] {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (e : E) (start : Space d) : InteriorLocalization S (stay D E) e start := by
  have hp : path S (stay D E) e start = greedyPath S start :=
    funext (fun n => (stay_eq_greedy hlocal hinfinite e start n).1)
  have hs : swept S (stay D E) e start = pathHistory (greedyPath S start) :=
    funext (fun n => (stay_eq_greedy hlocal hinfinite e start n).2)
  exact ⟨hp, hs, congrArg (interiorVisitTime D) hp,
    congrArg (interiorProjection D) hp, by rw [hp, hs]⟩

end Demon

theorem UnitPoissonCountLaw.demon_stay_interior_coupling
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (D : Set (Space d)) (start : Space d) :
    ∀ᵐ ω ∂μ, Demon.InteriorLocalization (config ω).1 (Demon.stay D Unit) () start := by
  filter_upwards [hProcess.ae_infinite hd] with ω hω
  exact Demon.stay_interior_localization (config ω).2 hω () start

/-- The interior trace has exactly the pushforward of the fresh cleaner law. -/
theorem UnitPoissonCountLaw.demon_stay_interior_hasLaw
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) :
    HasLaw (fun ω => interiorProjection D
      (Demon.path (config ω).1 (Demon.stay D Unit) () start))
      ((poissonGreedyLaw μ config start).map (interiorProjection D)) μ := by
  have hproj : HasLaw (interiorProjection D)
      ((poissonGreedyLaw μ config start).map (interiorProjection D))
      (poissonGreedyLaw μ config start) := ⟨(measurable_interiorProjection hD).aemeasurable, rfl⟩
  apply (hproj.fun_comp (hProcess.greedyPath_hasLaw start)).congr
  filter_upwards [hProcess.demon_stay_interior_coupling hd D start] with ω hω
  exact hω.projection_eq

/-- A single admissible policy works for all configurations on the common
Poisson probability space; no interior recurrence assumption is required. -/
theorem UnitPoissonCountLaw.exists_demon_interior_coupling
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) :
    ∃ π : Demon.Policy d D Unit,
      (∀ᵐ ω ∂μ, Demon.InteriorLocalization (config ω).1 π () start) ∧
      HasLaw (fun ω => interiorProjection D (Demon.path (config ω).1 π () start))
        ((poissonGreedyLaw μ config start).map (interiorProjection D)) μ :=
  ⟨Demon.stay D Unit, hProcess.demon_stay_interior_coupling hd D start,
    hProcess.demon_stay_interior_hasLaw hd hD start⟩

/-- For each ball there exists a demon whose interior walk couples exactly
with the fresh cleaner projected to that ball, retaining all swept history. -/
theorem UnitPoissonCountLaw.exists_demon_ball_coupling
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (center : Space d) (radius : ℝ) (start : Space d) :
    ∃ π : Demon.Policy d (ball center radius) Unit,
      (∀ᵐ ω ∂μ, Demon.InteriorLocalization (config ω).1 π () start) ∧
      HasLaw (fun ω => interiorProjection (ball center radius)
        (Demon.path (config ω).1 π () start))
        ((poissonGreedyLaw μ config start).map (interiorProjection (ball center radius))) μ :=
  hProcess.exists_demon_interior_coupling hd isOpen_ball.measurableSet start

end Capacity
