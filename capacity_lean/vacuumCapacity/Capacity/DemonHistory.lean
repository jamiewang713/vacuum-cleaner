import Capacity.DemonCoupling

/-! Dust bookkeeping for the full demon history. A search reveals an empty
region and removes only its selected endpoint, even after arbitrary restarts. -/

noncomputable section
open Set Metric
open scoped Classical

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def visitedPoints (S : Set (Space d)) (π : Policy d D E)
    (e : E) (start : Space d) (n : ℕ) : Set (Space d) :=
  {y | ∃ k ≤ n, path S π e start k = y}

theorem visitedPoints_subset_swept (S : Set (Space d)) (π : Policy d D E)
    (e : E) (start : Space d) (n : ℕ) :
    visitedPoints S π e start n ⊆ swept S π e start n := by
  rintro y ⟨k, hk, rfl⟩
  exact swept_mono S π e start hk (path_mem_swept S π e start k)

theorem mem_swept_iff_visited {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (π : Policy d D E) (e : E) (start : Space d) (n : ℕ)
    {y : Space d} (hy : y ∈ S) :
    y ∈ swept S π e start n ↔ y ∈ visitedPoints S π e start n := by
  refine ⟨?_, fun h => visitedPoints_subset_swept S π e start n h⟩
  induction n with
  | zero =>
      intro h
      exact ⟨0, le_rfl, (show y = start from h).symm⟩
  | succ n ih =>
      intro h
      by_cases hold : y ∈ swept S π e start n
      · obtain ⟨k, hk, heq⟩ := ih hold
        exact ⟨k, by omega, heq⟩
      · have hmin := (next_spec hlocal hinfinite π n e
          (record S π e start n)).2 y ⟨hy, hold⟩
        have hnext : y = path S π e start (n + 1) := by
          rw [swept_succ] at h
          rcases h with h | h | h | h
          · exact False.elim (hold h)
          · exact h
          · have hc : y = center π n e (record S π e start n) := h
            rw [hc, dist_self] at hmin
            have hz := dist_eq_zero.mp (le_antisymm hmin dist_nonneg)
            rw [path_succ, hc]
            exact hz
          · have hlt : dist (center π n e (record S π e start n)) y <
                dist (center π n e (record S π e start n))
                  (next S π n e (record S π e start n)) := by
              simpa only [mem_ball, dist_comm, path_succ] using h
            exact False.elim ((not_lt_of_ge hmin) hlt)
        exact ⟨n + 1, le_rfl, hnext.symm⟩

theorem fresh_configuration_eq {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (π : Policy d D E) (e : E) (start : Space d) (n : ℕ) :
    S \ swept S π e start n = S \ visitedPoints S π e start n := by
  ext y
  by_cases hy : y ∈ S
  · simp only [mem_sdiff, hy, true_and,
      mem_swept_iff_visited hlocal hinfinite π e start n hy]
  · simp [hy]

end Demon
end Capacity
