import Capacity.Definitions
import Capacity.LexChoice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic

/-!
# The deterministic vacuum-cleaner walk

The walk chooses a nearest unvisited point of a configuration. Local finiteness and infinitude
are properties of configurations in the existence proof, not new stochastic assumptions.
They will have to be established almost surely for the Poisson process before this walk can
be identified with the fresh path laws. Ties are resolved by the fixed lexicographic
coordinate order, so selection measurability does not require a no-ties assumption.
-/

noncomputable section

open Set

namespace Capacity

def LocallyFiniteConfiguration {d : ℕ} (S : Set (Space d)) : Prop :=
  ∀ u r, (S ∩ Metric.closedBall u r).Finite

theorem exists_nearest_unvisited_of_nonempty {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (u : Space d) (visited : Finset (Space d))
    (hne : (S \ (visited : Set (Space d))).Nonempty) :
    ∃ y ∈ S \ (visited : Set (Space d)),
      ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z := by
  obtain ⟨y₀, hy₀⟩ := hne
  let K := (S \ (visited : Set (Space d))) ∩ Metric.closedBall u (dist u y₀)
  have hK : K.Finite := (hlocal u (dist u y₀)).subset (fun _ hz => ⟨hz.1.1, hz.2⟩)
  have hKne : K.Nonempty := ⟨y₀, hy₀, by simp [Metric.mem_closedBall, dist_comm]⟩
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image K (dist u) hK hKne
  refine ⟨y, hy.1, ?_⟩
  intro z hz
  by_cases hdist : dist u z ≤ dist u y₀
  · exact hmin z ⟨hz, by simpa [Metric.mem_closedBall, dist_comm] using hdist⟩
  · have hybound : dist u y ≤ dist u y₀ := by
      simpa [Metric.mem_closedBall, dist_comm] using hy.2
    exact hybound.trans (le_of_lt (lt_of_not_ge hdist))

theorem exists_nearest_unvisited {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (u : Space d) (visited : Finset (Space d)) :
    ∃ y ∈ S \ (visited : Set (Space d)),
      ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z :=
  exists_nearest_unvisited_of_nonempty hlocal u visited
    (hinfinite.sdiff visited.finite_toSet).nonempty

theorem nearestMinimizers_finite {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (u : Space d) (visited : Finset (Space d)) :
    {y | y ∈ S \ (visited : Set (Space d)) ∧
      ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z}.Finite := by
  by_cases h : ∃ y ∈ S \ (visited : Set (Space d)),
      ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z
  · obtain ⟨w, hw, _⟩ := h
    apply (hlocal u (dist u w)).subset
    intro y hy
    exact ⟨hy.1.1, by simpa [Metric.mem_closedBall, dist_comm] using hy.2 w hw⟩
  · have heq : {y | y ∈ S \ (visited : Set (Space d)) ∧
        ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr (fun y hy => h ⟨y, hy⟩)
    rw [heq]
    exact finite_empty

def nearestUnvisited {d : ℕ} (S : Set (Space d))
    (u : Space d) (visited : Finset (Space d)) : Space d := by
  classical
  exact if ∃ y ∈ S \ (visited : Set (Space d)),
      ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z then
    finiteLexChoice {y | y ∈ S \ (visited : Set (Space d)) ∧
      ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z}
  else u

theorem nearestUnvisited_spec_of_nonempty {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (u : Space d) (visited : Finset (Space d))
    (hne : (S \ (visited : Set (Space d))).Nonempty) :
    nearestUnvisited S u visited ∈ S \ (visited : Set (Space d)) ∧
      ∀ z ∈ S \ (visited : Set (Space d)), dist u (nearestUnvisited S u visited) ≤ dist u z := by
  have h := exists_nearest_unvisited_of_nonempty hlocal u visited hne
  simp only [nearestUnvisited, if_pos h]
  exact (finiteLexChoice_spec (nearestMinimizers_finite hlocal u visited) h).1

theorem nearestUnvisited_spec {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (u : Space d) (visited : Finset (Space d)) :
    nearestUnvisited S u visited ∈ S \ (visited : Set (Space d)) ∧
      ∀ z ∈ S \ (visited : Set (Space d)), dist u (nearestUnvisited S u visited) ≤ dist u z := by
  exact nearestUnvisited_spec_of_nonempty hlocal u visited
    (hinfinite.sdiff visited.finite_toSet).nonempty

def IsGreedyChoice {d : ℕ} (S : Set (Space d)) (u : Space d)
    (visited : Finset (Space d)) (y : Space d) : Prop :=
  y ∈ S \ (visited : Set (Space d)) ∧
    ∀ z ∈ S \ (visited : Set (Space d)),
      dist u y ≤ dist u z ∧ (dist u y = dist u z → lexPoint y ≤ lexPoint z)

theorem nearestUnvisited_isGreedyChoice {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (u : Space d) (visited : Finset (Space d))
    (hne : (S \ (visited : Set (Space d))).Nonempty) :
    IsGreedyChoice S u visited (nearestUnvisited S u visited) := by
  have hnear := nearestUnvisited_spec_of_nonempty hlocal u visited hne
  refine ⟨hnear.1, fun z hz => ⟨hnear.2 z hz, ?_⟩⟩
  intro heq
  have hzmin : ∀ w ∈ S \ (visited : Set (Space d)), dist u z ≤ dist u w := by
    intro w hw
    rw [← heq]
    exact hnear.2 w hw
  have h := exists_nearest_unvisited_of_nonempty hlocal u visited hne
  have hlex := (finiteLexChoice_spec (nearestMinimizers_finite hlocal u visited) h).2 z
    ⟨hz, hzmin⟩
  simpa only [nearestUnvisited, if_pos h] using hlex

theorem IsGreedyChoice.unique {d : ℕ} {S : Set (Space d)} {u y z : Space d}
    {visited : Finset (Space d)} (hy : IsGreedyChoice S u visited y)
    (hz : IsGreedyChoice S u visited z) : y = z := by
  have hdist := le_antisymm (hy.2 z hz.1).1 (hz.2 y hy.1).1
  exact lexPoint_injective (le_antisymm ((hy.2 z hz.1).2 hdist) ((hz.2 y hy.1).2 hdist.symm))

theorem nearestUnvisited_eq_of_isGreedyChoice {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) {u y : Space d} {visited : Finset (Space d)}
    (hy : IsGreedyChoice S u visited y) : nearestUnvisited S u visited = y :=
  (nearestUnvisited_isGreedyChoice hlocal u visited ⟨y, hy.1⟩).unique hy

theorem nearestUnvisited_eq_self_of_empty {d : ℕ} {S : Set (Space d)}
    (u : Space d) (visited : Finset (Space d))
    (hempty : ¬ (S \ (visited : Set (Space d))).Nonempty) :
    nearestUnvisited S u visited = u := by
  have h : ¬ ∃ y ∈ S \ (visited : Set (Space d)),
      ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z :=
    fun ⟨y, hy, _⟩ => hempty ⟨y, hy⟩
  simp only [nearestUnvisited, if_neg h]

def walkState {d : ℕ} (S : Set (Space d)) (start : Space d) :
    ℕ → Space d × Finset (Space d) := by
  classical
  exact Nat.rec (start, {start}) (fun _ state =>
    let y := nearestUnvisited S state.1 state.2
    (y, insert y state.2))

def greedyPath {d : ℕ} (S : Set (Space d)) (start : Space d) : Path d :=
  fun n => (walkState S start n).1

@[simp] theorem greedyPath_zero {d : ℕ} (S : Set (Space d)) (start : Space d) :
    greedyPath S start 0 = start := rfl

theorem greedyPath_succ {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) :
    greedyPath S start (n + 1) =
      nearestUnvisited S (greedyPath S start n) (walkState S start n).2 := rfl

theorem visited_succ {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) :
    (walkState S start (n + 1)).2 =
      insert (greedyPath S start (n + 1)) (walkState S start n).2 := by
  classical
  rfl

theorem current_mem_visited {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) :
    greedyPath S start n ∈ (walkState S start n).2 := by
  classical
  cases n with
  | zero => simp [greedyPath, walkState]
  | succ n => rw [visited_succ]; exact Finset.mem_insert_self _ _

theorem greedyPath_step_spec {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) :
    greedyPath S start (n + 1) ∈ S ∧
      greedyPath S start (n + 1) ∉ (walkState S start n).2 ∧
      ∀ z ∈ S \ ((walkState S start n).2 : Set (Space d)),
        dist (greedyPath S start n) (greedyPath S start (n + 1)) ≤
          dist (greedyPath S start n) z := by
  have h := nearestUnvisited_spec hlocal hinfinite
    (greedyPath S start n) (walkState S start n).2
  rw [greedyPath_succ]
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem visited_eq_path_image {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) :
    (walkState S start n).2 = (Finset.range (n + 1)).image (greedyPath S start) := by
  classical
  induction n with
  | zero => simp [walkState, greedyPath]
  | succ n ih =>
    rw [visited_succ, Finset.range_add_one, Finset.image_insert, ih]

theorem greedyPath_step_ne {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) : greedyPath S start (n + 1) ≠ greedyPath S start n := by
  intro h
  have hfresh := (greedyPath_step_spec hlocal hinfinite start n).2.1
  rw [h] at hfresh
  exact hfresh (current_mem_visited S start n)

/-- The ball exposed during a step contains no still-unvisited configuration point. -/
theorem no_unvisited_point_in_step_ball {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) {z : Space d} (hz : z ∈ S)
    (hball : z ∈ Metric.ball (greedyPath S start n)
      (dist (greedyPath S start n) (greedyPath S start (n + 1)))) :
    z ∈ (walkState S start n).2 := by
  by_contra hnot
  have hmin := (greedyPath_step_spec hlocal hinfinite start n).2.2 z ⟨hz, hnot⟩
  have hdist : dist (greedyPath S start n) z <
      dist (greedyPath S start n) (greedyPath S start (n + 1)) := by
    simpa [Metric.mem_ball, dist_comm] using hball
  exact (not_lt_of_ge hmin) hdist

/-- A step reaching radius `ρ` leaves the fresh part of that open ball empty.
All previously visited points must be included in the exposed set `A`. -/
theorem greedy_long_step_fresh_ball_empty {d : ℕ} {S A : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) {ρ : ℝ}
    (hvisited : ((walkState S start n).2 : Set (Space d)) ⊆ A)
    (hstep : ρ ≤ dist (greedyPath S start n) (greedyPath S start (n + 1))) :
    Disjoint S (Metric.ball (greedyPath S start n) ρ \ A) := by
  refine Set.disjoint_left.mpr ?_
  intro z hzS hz
  have hzstep := Metric.ball_subset_ball hstep hz.1
  have hzvisited := no_unvisited_point_in_step_ball hlocal hinfinite start n hzS hzstep
  exact hz.2 (hvisited hzvisited)

/-- The test ball may be centered at a grid point near the current position. -/
theorem greedy_reaches_past_ball_empty {d : ℕ} {S A : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) (z : Space d) {ρ : ℝ}
    (hvisited : ((walkState S start n).2 : Set (Space d)) ⊆ A)
    (hstep : dist (greedyPath S start n) z + ρ ≤
      dist (greedyPath S start n) (greedyPath S start (n + 1))) :
    Disjoint S (Metric.ball z ρ \ A) := by
  refine Set.disjoint_left.mpr ?_
  intro y hyS hy
  have hydist : dist (greedyPath S start n) y <
      dist (greedyPath S start n) (greedyPath S start (n + 1)) := by
    calc
      _ ≤ dist (greedyPath S start n) z + dist z y := dist_triangle _ _ _
      _ < dist (greedyPath S start n) z + ρ := by
        have hyz : dist z y < ρ := by simpa [Metric.mem_ball, dist_comm] using hy.1
        linarith
      _ ≤ _ := hstep
  exact hy.2 (hvisited (no_unvisited_point_in_step_ball hlocal hinfinite start n hyS
    (by simpa [Metric.mem_ball, dist_comm] using hydist)))

end Capacity
