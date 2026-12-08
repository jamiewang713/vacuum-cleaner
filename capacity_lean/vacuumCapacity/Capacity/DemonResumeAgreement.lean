import Capacity.DemonResumeLaw

/-! Agreement of a demon resumed from an arbitrary recorded history with a
fresh cleaner, until the fresh cleaner hits that history or leaves the domain. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

theorem resumePath_succ (S : Set (Space d)) (π : Policy d D E) (e : E)
    (n : ℕ) (r : Record d) (k : ℕ) :
    resumePath S π e n r (k + 1) =
      next S π (n + k) e (resumeRecord S π e n r k) := by
  simp only [resumePath, resumeRecord, advance, Nat.add_succ, Function.update_self]

theorem resume_state_of_stays_inside {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (π : Policy d D E) (e : E) (n : ℕ) (r : Record d) (H : ℕ)
    (hinside : ∀ k < H, greedyPath (S \ history r n) (r.2 n) k ∈ D) :
    resumePath S π e n r H = greedyPath (S \ history r n) (r.2 n) H ∧
    history (resumeRecord S π e n r H) (n + H) =
      history r n ∪ pathHistory (greedyPath (S \ history r n) (r.2 n)) H := by
  have hrLocal := hlocal.mono (sdiff_subset : S \ history r n ⊆ S)
  have hrInfinite := infinite_sdiff_of_locallyFinite hlocal hinfinite (history_bounded r n)
  induction H with
  | zero =>
      refine ⟨by simp [resumePath, resumeRecord], ?_⟩
      simp only [resumeRecord, Nat.add_zero, pathHistory, greedyPath_zero]
      exact (union_eq_self_of_subset_right
        (singleton_subset_iff.mpr (history_current_mem r n))).symm
  | succ H ih =>
      have hp := ih (fun k hk => hinside k (by omega))
      have hc : center π (n + H) e (resumeRecord S π e n r H) =
          greedyPath (S \ history r n) (r.2 n) H := by
        rw [center_inside π (n + H) e _ (by
          change resumePath S π e n r H ∈ D
          rw [hp.1]
          exact hinside H (by omega))]
        exact hp.1
      have hn : resumePath S π e n r (H + 1) =
          greedyPath (S \ history r n) (r.2 n) (H + 1) := by
        rw [resumePath_succ]
        change nearestUnvisited (S \ history (resumeRecord S π e n r H) (n + H))
          (center π (n + H) e (resumeRecord S π e n r H)) ∅ = _
        rw [hc, hp.2, greedyPath_succ]
        apply nearestUnvisited_congr_remaining
        rw [Finset.coe_empty, sdiff_empty, pathHistory_greedyPath,
          ← Capacity.fresh_configuration_eq hrLocal hrInfinite]
        ext z
        simp only [mem_sdiff, mem_union]
        tauto
      refine ⟨hn, ?_⟩
      rw [resumeRecord, Nat.add_succ, advance_history, hp.2, hc]
      rw [← resumePath_succ, hn, pathHistory, union_assoc]

theorem resampledSuffix_eq_fresh_of_avoids
    (π : Policy d D E) (e : E) (n : ℕ) (r : Record d)
    (q : Configuration d) (hi : q.1.Infinite) (H : ℕ)
    (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ H →
      greedyPath q.1 (r.2 n) k ∉ closure (history r n))
    (hinside : ∀ k < H, greedyPath q.1 (r.2 n) k ∈ D) :
    ∀ k ≤ H, resampledSuffix π n ((e, r), q) k = greedyPath q.1 (r.2 n) k := by
  let S := q.1 \ closure (history r n)
  have hlocal : LocallyFiniteConfiguration S := q.2.mono sdiff_subset
  have hinfinite : S.Infinite :=
    infinite_sdiff_of_locallyFinite q.2 hi (history_bounded r n).closure
  have hrem : S \ history r n = S := by
    ext z
    simp only [S, mem_sdiff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hz => h.2 (subset_closure hz)⟩⟩
  have heq := greedyPath_erase_prefix_of_avoids q.2 hi (r.2 n) H havoid
  intro k hk
  have hs := (resume_state_of_stays_inside hlocal hinfinite π e n r k
    (fun j hj => by rw [hrem, heq j (by omega)]; exact hinside j (by omega))).1
  rw [hrem] at hs
  exact hs.trans (heq k hk)

end Demon
end Capacity
