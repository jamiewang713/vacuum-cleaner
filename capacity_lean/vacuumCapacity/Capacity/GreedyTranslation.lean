import Capacity.GreedyWalk

/-! Exact translation covariance of the deterministic greedy rule, including distance ties
and the convention for an exhausted finite configuration. -/

noncomputable section

open Set Metric

namespace Capacity

theorem LocallyFiniteConfiguration.translate {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) (a : Space d) :
    LocallyFiniteConfiguration ((fun y => a + y) '' S) := by
  intro u r
  have heq : ((fun y => a + y) '' S) ∩ closedBall u r =
      (fun y => a + y) '' (S ∩ closedBall (u - a) r) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hball⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      simpa only [mem_closedBall, dist_eq_norm,
        show a + z - u = z - (u - a) by abel] using hball
    · rintro ⟨z, ⟨hz, hball⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      simpa only [mem_closedBall, dist_eq_norm,
        show a + z - u = z - (u - a) by abel] using hball
  rw [heq]
  exact (hS (u - a) r).image _

theorem mem_translated_remaining_iff {d : ℕ} (a y : Space d) (S : Set (Space d))
    (visited : Finset (Space d)) :
    a + y ∈ ((fun z => a + z) '' S) \ (visited.image (fun z => a + z) : Set (Space d)) ↔
      y ∈ S \ (visited : Set (Space d)) := by
  classical
  simp

theorem IsGreedyChoice.translate {d : ℕ} {S : Set (Space d)} {u y : Space d}
    {visited : Finset (Space d)} (hy : IsGreedyChoice S u visited y) (a : Space d) :
    IsGreedyChoice ((fun z => a + z) '' S) (a + u)
      (visited.image (fun z => a + z)) (a + y) := by
  refine ⟨(mem_translated_remaining_iff a y S visited).mpr hy.1, ?_⟩
  intro z hz
  obtain ⟨w, _, rfl⟩ := hz.1
  have hw := (mem_translated_remaining_iff a w S visited).mp hz
  simpa only [dist_eq_norm, add_sub_add_left_eq_sub, lexPoint_add_le_iff] using hy.2 w hw

theorem nearestUnvisited_translate {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) (a u : Space d) (visited : Finset (Space d)) :
    nearestUnvisited ((fun y => a + y) '' S) (a + u) (visited.image (fun y => a + y)) =
      a + nearestUnvisited S u visited := by
  classical
  by_cases hne : (S \ (visited : Set (Space d))).Nonempty
  · exact nearestUnvisited_eq_of_isGreedyChoice (hS.translate a)
      ((nearestUnvisited_isGreedyChoice hS u visited hne).translate a)
  · have hne' : ¬ (((fun y => a + y) '' S) \
        (visited.image (fun y => a + y) : Set (Space d))).Nonempty := by
      rintro ⟨z, hz⟩
      obtain ⟨w, _, rfl⟩ := hz.1
      exact hne ⟨w, (mem_translated_remaining_iff a w S visited).mp hz⟩
    rw [nearestUnvisited_eq_self_of_empty _ _ hne', nearestUnvisited_eq_self_of_empty _ _ hne]

theorem walkState_translate {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) (a start : Space d) (n : ℕ) :
    walkState ((fun y => a + y) '' S) (a + start) n =
      (a + (walkState S start n).1, (walkState S start n).2.image (fun y => a + y)) := by
  classical
  induction n with
  | zero => simp [walkState]
  | succ n ih =>
      simp only [walkState] at ih ⊢
      rw [ih]
      simp only [nearestUnvisited_translate hS, Finset.image_insert]

theorem greedyPath_translate {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) (a start : Space d) :
    greedyPath ((fun y => a + y) '' S) (a + start) =
      fun n => a + greedyPath S start n := by
  funext n
  exact congrArg Prod.fst (walkState_translate hS a start n)

end Capacity
