import Capacity.GreedyExterior

/-! Restarting the greedy cleaner and deleting points which its fresh continuation
does not select. These are deterministic identities for the fixed lexicographic
tie convention. They do not assume or assert a conditional Poisson fill-in law. -/

noncomputable section

open Set
open scoped Classical

namespace Capacity

theorem nearestUnvisited_congr_remaining {d : ℕ} {S S' : Set (Space d)}
    (u : Space d) (visited visited' : Finset (Space d))
    (h : S \ (visited : Set (Space d)) = S' \ (visited' : Set (Space d))) :
    nearestUnvisited S u visited = nearestUnvisited S' u visited' := by
  simp only [nearestUnvisited, h]

theorem greedy_restart_state {d : ℕ} (S : Set (Space d)) (start : Space d) (n k : ℕ) :
    greedyPath (S \ ((walkState S start n).2 : Set (Space d))) (greedyPath S start n) k =
      greedyPath S start (n + k) ∧
    (walkState S start n).2 ∪
      (walkState (S \ ((walkState S start n).2 : Set (Space d)))
        (greedyPath S start n) k).2 = (walkState S start (n + k)).2 := by
  let V := (walkState S start n).2
  let u := greedyPath S start n
  let S' := S \ (V : Set (Space d))
  change greedyPath S' u k = greedyPath S start (n + k) ∧
    V ∪ (walkState S' u k).2 = (walkState S start (n + k)).2
  induction k with
  | zero =>
      constructor
      · simp only [greedyPath_zero, Nat.add_zero, u]
      · change V ∪ {u} = V
        ext z
        simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (hz | rfl)
          · exact hz
          · exact current_mem_visited S start n
        · exact Or.inl
  | succ k ih =>
      have hrem : S' \ ((walkState S' u k).2 : Set (Space d)) =
          S \ ((walkState S start (n + k)).2 : Set (Space d)) := by
        rw [← ih.2]
        ext z
        simp only [S', mem_sdiff, Finset.mem_coe, Finset.mem_union]
        tauto
      have hnext : greedyPath S' u (k + 1) = greedyPath S start (n + (k + 1)) := by
        rw [← Nat.add_assoc, greedyPath_succ, greedyPath_succ, ih.1]
        exact nearestUnvisited_congr_remaining _ _ _ hrem
      refine ⟨hnext, ?_⟩
      rw [← Nat.add_assoc, visited_succ, visited_succ, ← ih.2]
      have hnext' : greedyPath S' u (k + 1) = greedyPath S start (n + k + 1) := by
        simpa only [Nat.add_assoc] using hnext
      rw [hnext']
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto

theorem greedyPath_restart {d : ℕ} (S : Set (Space d)) (start : Space d) (n k : ℕ) :
    greedyPath (S \ ((walkState S start n).2 : Set (Space d))) (greedyPath S start n) k =
      greedyPath S start (n + k) :=
  (greedy_restart_state S start n k).1

theorem greedyPath_restart_outside_history {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n k : ℕ) :
    greedyPath (S \ sweptHistory S start n) (greedyPath S start n) k =
      greedyPath S start (n + k) := by
  rw [fresh_configuration_eq hlocal hinfinite]
  exact greedyPath_restart S start n k

theorem nearestUnvisited_erase_of_not_mem {d : ℕ} {S F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (u : Space d) (visited : Finset (Space d))
    (havoid : nearestUnvisited S u visited ∉ F) :
    nearestUnvisited (S \ F) u visited = nearestUnvisited S u visited := by
  have hchoice := nearestUnvisited_isGreedyChoice hlocal u visited
    (hinfinite.sdiff visited.finite_toSet).nonempty
  apply nearestUnvisited_eq_of_isGreedyChoice (hlocal.mono sdiff_subset)
  refine ⟨⟨⟨hchoice.1.1, havoid⟩, hchoice.1.2⟩, ?_⟩
  intro z hz
  exact hchoice.2 z ⟨hz.1.1, hz.2⟩

theorem walkState_erase_of_avoids {d : ℕ} {S F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (H : ℕ)
    (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ H → greedyPath S start k ∉ F) :
    walkState (S \ F) start H = walkState S start H := by
  induction H with
  | zero => rfl
  | succ H ih =>
      have hprev := ih (fun k hk hkH => havoid k hk (by omega))
      have hnext := nearestUnvisited_erase_of_not_mem hlocal hinfinite
        (greedyPath S start H) (walkState S start H).2 (havoid (H + 1) (by omega) le_rfl)
      change (nearestUnvisited (S \ F) (walkState (S \ F) start H).1
          (walkState (S \ F) start H).2,
        insert (nearestUnvisited (S \ F) (walkState (S \ F) start H).1
          (walkState (S \ F) start H).2) (walkState (S \ F) start H).2) =
        (nearestUnvisited S (walkState S start H).1 (walkState S start H).2,
          insert (nearestUnvisited S (walkState S start H).1 (walkState S start H).2)
            (walkState S start H).2)
      rw [hprev]
      change nearestUnvisited (S \ F) (walkState S start H).1 (walkState S start H).2 =
        nearestUnvisited S (walkState S start H).1 (walkState S start H).2 at hnext
      rw [hnext]

theorem greedyPath_erase_prefix_of_avoids {d : ℕ} {S F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (H : ℕ)
    (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ H → greedyPath S start k ∉ F) :
    ∀ k ≤ H, greedyPath (S \ F) start k = greedyPath S start k := by
  intro k hk
  exact congrArg Prod.fst (walkState_erase_of_avoids hlocal hinfinite start k
    (fun j hj hjk => havoid j hj (hjk.trans hk)))

/-- A filled configuration agreeing outside the revealed history gives exactly
the actual future on every finite interval during which it selects no old-history
point. No coupling of the two probability laws is asserted here. -/
theorem greedyPath_continuation_eq_of_fill_avoids {d : ℕ} {S filled : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (hfilled : LocallyFiniteConfiguration filled)
    (start : Space d) (n H : ℕ)
    (hagree : filled \ sweptHistory S start n = S \ sweptHistory S start n)
    (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ H →
      greedyPath filled (greedyPath S start n) k ∉ sweptHistory S start n) :
    ∀ k ≤ H, greedyPath S start (n + k) = greedyPath filled (greedyPath S start n) k := by
  have hremaining : (S \ sweptHistory S start n).Infinite := by
    rw [fresh_configuration_eq hlocal hinfinite]
    exact hinfinite.sdiff (walkState S start n).2.finite_toSet
  have hfilledInfinite : filled.Infinite :=
    (hagree.symm ▸ hremaining).mono sdiff_subset
  intro k hk
  calc
    _ = greedyPath (S \ sweptHistory S start n) (greedyPath S start n) k :=
      (greedyPath_restart_outside_history hlocal hinfinite start n k).symm
    _ = greedyPath (filled \ sweptHistory S start n) (greedyPath S start n) k := by rw [hagree]
    _ = _ := greedyPath_erase_prefix_of_avoids hfilled hfilledInfinite _ H havoid k hk

end Capacity
