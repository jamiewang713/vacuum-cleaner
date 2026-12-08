import Capacity.PoissonNoTies
import Capacity.PathHistory

/-! At every finite Poisson exploration time, closing the swept history removes
no additional unvisited point. Radial uniqueness is derived from the original
Poisson law. The corresponding deterministic statement keeps it explicit. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem mem_closure_sweptHistory_iff_visited {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (hties : ∀ x ∈ insert start S, Set.InjOn (dist x) S)
    (n : ℕ) {y : Space d} (hyS : y ∈ S) :
    y ∈ closure (sweptHistory S start n) ↔ y ∈ (walkState S start n).2 := by
  induction n with
  | zero => simp [sweptHistory, walkState]
  | succ n ih =>
      constructor
      · intro hy
        have hr : 0 < dist (greedyPath S start n) (greedyPath S start (n + 1)) :=
          dist_pos.mpr (greedyPath_step_ne hlocal hinfinite start n).symm
        rw [sweptHistory_succ, ← singleton_union, closure_union,
          isClosed_singleton.closure_eq, closure_union,
          show closure (stepBall S start n) =
            closedBall (greedyPath S start n)
              (dist (greedyPath S start n) (greedyPath S start (n + 1))) from
            closure_ball _ hr.ne'] at hy
        rw [visited_succ]
        rcases hy with hy | hy | hy
        · exact Finset.mem_insert.mpr (Or.inl hy)
        · exact Finset.mem_insert.mpr (Or.inr (ih.mp hy))
        · by_cases hv : y ∈ (walkState S start n).2
          · exact Finset.mem_insert.mpr (Or.inr hv)
          · have hs := greedyPath_step_spec hlocal hinfinite start n
            have hle : dist (greedyPath S start n) y ≤
                dist (greedyPath S start n) (greedyPath S start (n + 1)) := by
              change dist y (greedyPath S start n) ≤ _ at hy
              rwa [dist_comm y] at hy
            have hcenter : greedyPath S start n ∈ insert start S := by
              cases n with
              | zero => exact Or.inl rfl
              | succ k => exact Or.inr (greedyPath_step_spec hlocal hinfinite start k).1
            have heq := hties _ hcenter hyS hs.1 (le_antisymm hle (hs.2.2 y ⟨hyS, hv⟩))
            exact Finset.mem_insert.mpr (Or.inl heq)
      · exact fun hy => subset_closure (visited_subset_sweptHistory S start (n + 1) hy)

theorem fresh_closed_configuration_eq {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (hties : ∀ x ∈ insert start S, Set.InjOn (dist x) S) (n : ℕ) :
    S \ closure (sweptHistory S start n) = S \ sweptHistory S start n := by
  ext y
  by_cases hy : y ∈ S
  · simp only [mem_sdiff, hy, true_and,
      mem_closure_sweptHistory_iff_visited hlocal hinfinite start hties n hy,
      mem_sweptHistory_iff_visited hlocal hinfinite start n hy]
  · simp only [mem_sdiff, hy, false_and]

/-- Simultaneous in all finite times; the only stochastic input is the original
unit Poisson count law, with positive dimension and a deterministic start. -/
theorem UnitPoissonCountLaw.fresh_closed_configuration_eq_ae
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      (config ω).1 \ closure (sweptHistory (config ω).1 start n) =
        (config ω).1 \ sweptHistory (config ω).1 start n := by
  filter_upwards [hProcess.ae_infinite hd, hProcess.radial_injective_ae hd start]
    with ω hi ht
  intro n
  exact fresh_closed_configuration_eq (config ω).2 hi start ht n

end Capacity
