import Capacity.GreedyWalk
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Deterministic geometry of the cleaner's explored set.

Open step balls are used, with visited points inserted separately. This convention handles
ties without declaring other unvisited points on a step sphere to have been removed.
Identification with a Poisson exploration filtration is a further stochastic task.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

def stepBall {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) : Set (Space d) :=
  ball (greedyPath S start n) (dist (greedyPath S start n) (greedyPath S start (n + 1)))

def sweptHistory {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) : Set (Space d) :=
  ((walkState S start n).2 : Set (Space d)) ∪ ⋃ k ∈ Finset.range n, stepBall S start k

theorem visited_mono {d : ℕ} (S : Set (Space d)) (start : Space d) {n m : ℕ}
    (hnm : n ≤ m) : (walkState S start n).2 ⊆ (walkState S start m).2 := by
  rw [visited_eq_path_image, visited_eq_path_image]
  exact Finset.image_subset_image (Finset.range_mono (by omega))

theorem visited_subset_sweptHistory {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) :
    ((walkState S start n).2 : Set (Space d)) ⊆ sweptHistory S start n :=
  subset_union_left

theorem sweptHistory_measurable {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) :
    MeasurableSet (sweptHistory S start n) :=
  (walkState S start n).2.finite_toSet.measurableSet.union
    ((Finset.range n).measurableSet_biUnion (fun _ _ => isOpen_ball.measurableSet))

theorem sweptHistory_bounded {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) :
    Bornology.IsBounded (sweptHistory S start n) :=
  (walkState S start n).2.finite_toSet.isBounded.union
    ((Bornology.isBounded_biUnion_finset _).mpr (fun _ _ => isBounded_ball))

theorem sweptHistory_mono {d : ℕ} (S : Set (Space d)) (start : Space d) :
    Monotone (sweptHistory S start) := by
  intro n m hnm
  apply union_subset_union (visited_mono S start hnm)
  intro y hy
  obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
  exact mem_iUnion₂.mpr ⟨k, (Finset.range_mono hnm) hk, hyk⟩

theorem sweptHistory_succ {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) :
    sweptHistory S start (n + 1) =
      insert (greedyPath S start (n + 1)) (sweptHistory S start n ∪ stepBall S start n) := by
  classical
  ext y
  simp only [sweptHistory, visited_succ, Finset.coe_insert, Finset.range_add_one,
    mem_union, mem_insert_iff, mem_iUnion, Finset.mem_insert]
  simp only [exists_prop, or_and_right, exists_or, exists_eq_left]
  aesop

theorem mem_sweptHistory_iff_visited {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) {y : Space d} (hyS : y ∈ S) :
    y ∈ sweptHistory S start n ↔ y ∈ (walkState S start n).2 := by
  constructor
  · intro hy
    rcases hy with hv | hb
    · exact hv
    · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hb
      exact visited_mono S start (Nat.le_of_lt (Finset.mem_range.mp hk))
        (no_unvisited_point_in_step_ball hlocal hinfinite start k hyS hyk)
  · exact fun hy => visited_subset_sweptHistory S start n hy

/-- Removing the explored history leaves exactly the unvisited configuration. -/
theorem fresh_configuration_eq {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) :
    S \ sweptHistory S start n = S \ ((walkState S start n).2 : Set (Space d)) := by
  ext y
  by_cases hyS : y ∈ S
  · simp only [mem_sdiff, hyS, true_and,
      mem_sweptHistory_iff_visited hlocal hinfinite start n hyS, Finset.mem_coe]
  · simp only [mem_sdiff, hyS, false_and]

theorem next_point_not_mem_sweptHistory {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) :
    greedyPath S start (n + 1) ∉ sweptHistory S start n := by
  have hs := greedyPath_step_spec hlocal hinfinite start n
  rw [mem_sweptHistory_iff_visited hlocal hinfinite start n hs.1]
  exact hs.2.1

theorem fresh_stepBall_empty {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) :
    Disjoint S (stepBall S start n \ sweptHistory S start n) :=
  greedy_long_step_fresh_ball_empty hlocal hinfinite start n
    (visited_subset_sweptHistory S start n) le_rfl

/-- At positive dimension the visited endpoint has zero volume. -/
theorem sweptHistory_volume_succ {d : ℕ} (hd : 0 < d)
    (S : Set (Space d)) (start : Space d) (n : ℕ) :
    volume (sweptHistory S start (n + 1)) = volume (sweptHistory S start n) +
      volume (stepBall S start n \ sweptHistory S start n) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [sweptHistory_succ, measure_congr (insert_ae_eq_self _ _)]
  have h := measure_inter_add_sdiff (sweptHistory S start n ∪ stepBall S start n)
    (sweptHistory_measurable S start n) (μ := volume)
  simpa only [union_inter_cancel_left, union_sdiff_left] using h.symm

end Capacity
