import Capacity.ExplorationGeometry
import Capacity.ThickenedRelaxation
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Deterministic locality of the actual greedy rule, including its tie convention.
Agreement on a closed step ball preserves the entire set of minimizers, and hence the
lexicographically chosen next point. No absence-of-ties assumption is used. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem nearestUnvisited_congr_minimizers {d : ℕ} {S S' : Set (Space d)}
    (u : Space d) (visited : Finset (Space d))
    (h : ∀ y, (y ∈ S \ (visited : Set (Space d)) ∧
      ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z) ↔
      (y ∈ S' \ (visited : Set (Space d)) ∧
      ∀ z ∈ S' \ (visited : Set (Space d)), dist u y ≤ dist u z)) :
    nearestUnvisited S u visited = nearestUnvisited S' u visited := by
  classical
  have hp : (fun y => y ∈ S \ (visited : Set (Space d)) ∧
      ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z) =
      (fun y => y ∈ S' \ (visited : Set (Space d)) ∧
      ∀ z ∈ S' \ (visited : Set (Space d)), dist u y ≤ dist u z) :=
    funext (fun y => propext (h y))
  exact congrArg (fun P : Space d → Prop =>
    if ∃ y, P y then finiteLexChoice {y | P y} else u) hp

theorem nearest_spec_transfer {d : ℕ} {S S' : Set (Space d)}
    (u : Space d) (visited : Finset (Space d)) {R : ℝ}
    (hagree : ∀ z, dist u z ≤ R → (z ∈ S ↔ z ∈ S'))
    {y : Space d} (hy : y ∈ S \ (visited : Set (Space d)) ∧
      ∀ z ∈ S \ (visited : Set (Space d)), dist u y ≤ dist u z)
    (hyR : dist u y ≤ R) :
    y ∈ S' \ (visited : Set (Space d)) ∧
      ∀ z ∈ S' \ (visited : Set (Space d)), dist u y ≤ dist u z := by
  refine ⟨⟨(hagree y hyR).mp hy.1.1, hy.1.2⟩, ?_⟩
  intro z hz
  by_cases hzR : dist u z ≤ R
  · exact hy.2 z ⟨(hagree z hzR).mpr hz.1, hz.2⟩
  · exact hyR.trans (le_of_lt (lt_of_not_ge hzR))

theorem nearestUnvisited_eq_of_agree_ball {d : ℕ} {S S' : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (u : Space d) (visited : Finset (Space d)) {R : ℝ}
    (hR : dist u (nearestUnvisited S u visited) ≤ R)
    (hagree : ∀ z, dist u z ≤ R → (z ∈ S ↔ z ∈ S')) :
    nearestUnvisited S u visited = nearestUnvisited S' u visited := by
  have hw := nearestUnvisited_spec hlocal hinfinite u visited
  have hw' := nearest_spec_transfer u visited hagree hw hR
  apply nearestUnvisited_congr_minimizers
  intro y
  constructor
  · intro hy
    exact nearest_spec_transfer u visited hagree hy ((hy.2 _ hw.1).trans hR)
  · intro hy
    exact nearest_spec_transfer u visited (fun z hz => (hagree z hz).symm) hy
      ((hy.2 _ hw'.1).trans hR)

/-- Changing points only in `F` cannot change a step whose closed ball avoids `F`. -/
theorem nearestUnvisited_eq_of_agree_outside {d : ℕ} {S S' F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (u : Space d) (visited : Finset (Space d)) (hagree : S \ F = S' \ F)
    (hdisj : Disjoint F (closedBall u (dist u (nearestUnvisited S u visited)))) :
    nearestUnvisited S u visited = nearestUnvisited S' u visited := by
  apply nearestUnvisited_eq_of_agree_ball hlocal hinfinite u visited le_rfl
  intro z hz
  have hzF : z ∉ F := fun hzF => Set.disjoint_left.mp hdisj hzF
    (by simpa [mem_closedBall, dist_comm] using hz)
  have hmem : z ∈ S \ F ↔ z ∈ S' \ F := by rw [hagree]
  simpa only [mem_sdiff, hzF, not_false_eq_true, and_true] using hmem

theorem walkState_eq_of_agree_outside {d : ℕ} {S S' F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (hagree : S \ F = S' \ F) (n : ℕ) :
    (∀ k < n, Disjoint F (closedBall (greedyPath S start k)
      (dist (greedyPath S start k) (greedyPath S start (k + 1))))) →
    walkState S start n = walkState S' start n := by
  classical
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hdisj
    have hprev := ih (fun k hk => hdisj k (Nat.lt_succ_of_lt hk))
    have hnext := nearestUnvisited_eq_of_agree_outside hlocal hinfinite
      (greedyPath S start n) (walkState S start n).2 hagree (hdisj n (Nat.lt_succ_self n))
    change (nearestUnvisited S (walkState S start n).1 (walkState S start n).2,
      insert (nearestUnvisited S (walkState S start n).1 (walkState S start n).2)
        (walkState S start n).2) =
      (nearestUnvisited S' (walkState S' start n).1 (walkState S' start n).2,
      insert (nearestUnvisited S' (walkState S' start n).1 (walkState S' start n).2)
        (walkState S' start n).2)
    change nearestUnvisited S (walkState S start n).1 (walkState S start n).2 =
      nearestUnvisited S' (walkState S start n).1 (walkState S start n).2 at hnext
    rw [← hprev, hnext]

theorem closed_stepBall_subset_closure_sweptHistory {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) {k n : ℕ} (hkn : k < n) :
    closedBall (greedyPath S start k)
      (dist (greedyPath S start k) (greedyPath S start (k + 1))) ⊆
      closure (sweptHistory S start n) := by
  have hr : dist (greedyPath S start k) (greedyPath S start (k + 1)) ≠ 0 :=
    dist_ne_zero.mpr (greedyPath_step_ne hlocal hinfinite start k).symm
  rw [← closure_ball _ hr]
  apply closure_mono
  intro y hy
  exact Or.inr (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkn, hy⟩)

/-- In particular, points beyond the thickened swept history have not affected the prefix. -/
theorem walkState_eq_of_disjoint_thickened_history {d : ℕ} {S S' F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) (hagree : S \ F = S' \ F) (ε : ℝ)
    (hdisj : Disjoint F (cthickening ε (sweptHistory S start n))) :
    walkState S start n = walkState S' start n := by
  apply walkState_eq_of_agree_outside hlocal hinfinite start hagree n
  intro k hkn
  exact hdisj.mono_right
    ((closed_stepBall_subset_closure_sweptHistory hlocal hinfinite start hkn).trans
      (Metric.closure_subset_cthickening ε _))

/-- Locality holds simultaneously at every time of the revealed prefix. -/
theorem walkState_prefix_eq_of_disjoint_thickened_history {d : ℕ}
    {S S' F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) (hagree : S \ F = S' \ F) (ε : ℝ)
    (hdisj : Disjoint F (cthickening ε (sweptHistory S start n))) :
    ∀ k ≤ n, walkState S start k = walkState S' start k := by
  intro k hkn
  apply walkState_eq_of_agree_outside hlocal hinfinite start hagree k
  intro j hjk
  exact hdisj.mono_right
    ((closed_stepBall_subset_closure_sweptHistory hlocal hinfinite start
      (lt_of_lt_of_le hjk hkn)).trans (Metric.closure_subset_cthickening ε _))

theorem sweptHistory_eq_of_walkState_prefix_eq {d : ℕ} {S S' : Set (Space d)}
    (start : Space d) (n : ℕ)
    (hprefix : ∀ k ≤ n, walkState S start k = walkState S' start k) :
    sweptHistory S start n = sweptHistory S' start n := by
  have hpath : ∀ k ≤ n, greedyPath S start k = greedyPath S' start k :=
    fun k hk => congrArg Prod.fst (hprefix k hk)
  unfold sweptHistory
  rw [hprefix n le_rfl]
  congr 1
  apply iUnion_congr
  intro k
  apply iUnion_congr
  intro hk
  have hkn := Finset.mem_range.mp hk
  simp only [stepBall, hpath k (Nat.le_of_lt hkn), hpath (k + 1) hkn]

theorem sweptHistory_eq_of_disjoint_thickened_history {d : ℕ}
    {S S' F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) (hagree : S \ F = S' \ F) (ε : ℝ)
    (hdisj : Disjoint F (cthickening ε (sweptHistory S start n))) :
    sweptHistory S start n = sweptHistory S' start n :=
  sweptHistory_eq_of_walkState_prefix_eq start n
    (walkState_prefix_eq_of_disjoint_thickened_history hlocal hinfinite
      start n hagree ε hdisj)

/-- Removing a region outside the thickened history preserves the entire prefix. -/
theorem walkState_prefix_eq_erase_of_disjoint_thickened_history {d : ℕ}
    {S F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) (ε : ℝ)
    (hdisj : Disjoint F (cthickening ε (sweptHistory S start n))) :
    ∀ k ≤ n, walkState S start k = walkState (S \ F) start k := by
  apply walkState_prefix_eq_of_disjoint_thickened_history hlocal hinfinite
    start n _ ε hdisj
  ext y
  simp

/-- A relaxed ball contains a large region which can be erased without changing the prefix.
The volume is outside the retained thickening, so boundary ties cause no difficulty. -/
theorem ThickLocallyRelaxed.exists_fresh_region_preserving_prefix {d : ℕ} (hd : 0 < d)
    {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) {z : Space d} {r ρ : ℝ}
    (hrelaxed : ThickLocallyRelaxed (sweptHistory S start n) z r)
    (hρ : inductionMinRadius d ≤ ρ) (hρr : ρ ≤ r) :
    ∃ F : Set (Space d), MeasurableSet F ∧ Bornology.IsBounded F ∧
      F ⊆ ball z ρ ∧
      Disjoint F (cthickening (Real.sqrt d) (sweptHistory S start n)) ∧
      volume (ball z ρ) / 2 ≤ volume F ∧
      ∀ k ≤ n, walkState S start k = walkState (S \ F) start k := by
  let F := ball z ρ \ cthickening (Real.sqrt d) (sweptHistory S start n)
  have hdisj : Disjoint F (cthickening (Real.sqrt d) (sweptHistory S start n)) :=
    Set.disjoint_left.mpr (fun _ hy hyt => hy.2 hyt)
  refine ⟨F, isOpen_ball.measurableSet.diff isClosed_cthickening.measurableSet,
    isBounded_ball.subset sdiff_subset, sdiff_subset, hdisj,
    hrelaxed.thickened_fresh_volume hd hρ hρr, ?_⟩
  exact walkState_prefix_eq_erase_of_disjoint_thickened_history hlocal hinfinite
    start n (Real.sqrt d) hdisj

end Capacity
