import Capacity.DemonMeasurability
import Capacity.GreedyLocality

/-!
Exact coupling identities for the outside-restart demon. All histories include
every completed search, including searches centered outside the domain.
The probabilistic law of a fresh fill-in is a separate theorem.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical

namespace Capacity
namespace Demon

variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

@[simp] theorem observed_idempotent (n : ℕ) (r : Record d) :
    observed n (observed n r) = observed n r := by
  apply Prod.ext <;> funext k
  · by_cases hk : k < n <;> simp [observed, hk]
  · simp [observed, min_assoc]

@[simp] theorem center_observed (π : Policy d D E) (n : ℕ) (e : E) (r : Record d) :
    center π n e (observed n r) = center π n e r := by
  simp only [center, observed_endpoint, observed_idempotent]

/-- The demon that always restarts at the current outside endpoint. -/
def stay (D : Set (Space d)) (E : Type*) [MeasurableSpace E] : Policy d D E where
  restart n p := p.2.2 n
  measurable_restart n := by fun_prop
  outside _ _ _ h := h

@[simp] theorem center_stay (n : ℕ) (e : E) (r : Record d) :
    center (stay D E) n e r = r.2 n := by
  simp [center, stay]

/-- A policy for a larger domain also gives a policy for a smaller domain.
The full exploration clock and record are retained. -/
def restrictDomain {D' : Set (Space d)} (π : Policy d D E)
    (hD : MeasurableSet D) (hsub : D' ⊆ D) : Policy d D' E where
  restart n p := center π n p.1 p.2
  measurable_restart n := measurable_center π hD n
  outside n e r hout := by
    by_cases hin : r.2 n ∈ D
    · simpa [center, hin] using hout
    · exact fun h => center_outside π n e r hin (hsub h)

@[simp] theorem center_restrictDomain {D' : Set (Space d)} (π : Policy d D E)
    (hD : MeasurableSet D) (hsub : D' ⊆ D) (n : ℕ) (e : E) (r : Record d) :
    center (restrictDomain π hD hsub) n e r = center π n e r := by
  by_cases hin : r.2 n ∈ D'
  · simp only [center, if_pos hin, if_pos (hsub hin)]
  · simp only [center, if_neg hin, restrictDomain]
    exact center_observed π n e r

theorem record_restrictDomain {D' : Set (Space d)} (π : Policy d D E)
    (hD : MeasurableSet D) (hsub : D' ⊆ D) (S : Set (Space d))
    (e : E) (start : Space d) (n : ℕ) :
    record S (restrictDomain π hD hsub) e start n = record S π e start n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [record, ih, advance, next, center_restrictDomain]

theorem path_restrictDomain {D' : Set (Space d)} (π : Policy d D E)
    (hD : MeasurableSet D) (hsub : D' ⊆ D) (S : Set (Space d))
    (e : E) (start : Space d) :
    path S (restrictDomain π hD hsub) e start = path S π e start := by
  funext n
  simp only [path, record_restrictDomain]

theorem swept_restrictDomain {D' : Set (Space d)} (π : Policy d D E)
    (hD : MeasurableSet D) (hsub : D' ⊆ D) (S : Set (Space d))
    (e : E) (start : Space d) (n : ℕ) :
    swept S (restrictDomain π hD hsub) e start n = swept S π e start n := by
  simp only [swept, record_restrictDomain]

/-- Keeping the current search center gives exactly the ordinary cleaner,
including its full swept history. -/
theorem stay_eq_greedy {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (e : E) (start : Space d) (n : ℕ) :
    path S (stay D E) e start n = greedyPath S start n ∧
    swept S (stay D E) e start n = pathHistory (greedyPath S start) n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      have hc : center (stay D E) n e (record S (stay D E) e start n) =
          greedyPath S start n := (center_stay n e _).trans ih.1
      have hn : path S (stay D E) e start (n + 1) = greedyPath S start (n + 1) := by
        rw [path_succ]
        change nearestUnvisited (S \ swept S (stay D E) e start n)
          (center (stay D E) n e (record S (stay D E) e start n)) ∅ = _
        rw [hc, ih.2, pathHistory_greedyPath, greedyPath_succ]
        apply nearestUnvisited_congr_remaining
        simpa only [Finset.coe_empty, sdiff_empty] using
          fresh_configuration_eq hlocal hinfinite start n
      refine ⟨hn, ?_⟩
      rw [swept_succ, ih.2, hn, hc, pathHistory]

/-- Changes in a region missed by all closed search balls preserve the record.
Closed balls make this valid even for adversarially chosen tie centers. -/
theorem record_eq_of_agree_outside {S S' F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (π : Policy d D E) (e : E) (start : Space d) (hagree : S \ F = S' \ F)
    (n : ℕ)
    (hdisj : ∀ k < n, Disjoint F
      (closedBall (center π k e (record S π e start k))
        (dist (center π k e (record S π e start k)) (path S π e start (k + 1))))) :
    record S π e start n = record S' π e start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hp := ih (fun k hk => hdisj k (by omega))
      have hi := infinite_sdiff_of_locallyFinite hlocal hinfinite
        (history_bounded (record S π e start n) n)
      have ha : (S \ history (record S π e start n) n) \ F =
          (S' \ history (record S π e start n) n) \ F := by
        have heq := congrArg (fun A => A \ history (record S π e start n) n) hagree
        convert heq using 1 <;> ext z <;> simp only [mem_sdiff] <;> tauto
      have hn := nearestUnvisited_eq_of_agree_outside
        (hlocal.mono sdiff_subset) hi
        (center π n e (record S π e start n)) ∅ ha
        (by simpa only [path_succ, next] using hdisj n (by omega))
      change advance S π n e (record S π e start n) =
        advance S' π n e (record S' π e start n)
      rw [← hp]
      simp only [advance, next, hn]

/-- Restart from the remaining configuration at time n. Until that fresh path
leaves D, the demon cannot intervene and both path and accumulated history agree. -/
theorem continuation_state_of_stays_inside {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (π : Policy d D E) (e : E) (start : Space d) (n H : ℕ)
    (hinside : ∀ k < H,
      greedyPath (S \ swept S π e start n) (path S π e start n) k ∈ D) :
    path S π e start (n + H) =
        greedyPath (S \ swept S π e start n) (path S π e start n) H ∧
    swept S π e start (n + H) = swept S π e start n ∪
      pathHistory (greedyPath (S \ swept S π e start n) (path S π e start n)) H := by
  have hrLocal := hlocal.mono (sdiff_subset :
    S \ swept S π e start n ⊆ S)
  have hrInfinite := infinite_sdiff_of_locallyFinite hlocal hinfinite
    (history_bounded (record S π e start n) n)
  induction H with
  | zero =>
      refine ⟨by simp, ?_⟩
      simp only [Nat.add_zero, pathHistory, greedyPath_zero]
      exact (union_eq_self_of_subset_right
        (singleton_subset_iff.mpr (path_mem_swept S π e start n))).symm
  | succ H ih =>
      have hp := ih (fun k hk => hinside k (by omega))
      have hc : center π (n + H) e (record S π e start (n + H)) =
          greedyPath (S \ swept S π e start n) (path S π e start n) H := by
        rw [center_inside π (n + H) e _ (by
          change path S π e start (n + H) ∈ D
          rw [hp.1]
          exact hinside H (by omega))]
        exact hp.1
      have hn : path S π e start (n + (H + 1)) =
          greedyPath (S \ swept S π e start n) (path S π e start n) (H + 1) := by
        rw [← Nat.add_assoc, path_succ]
        change nearestUnvisited (S \ swept S π e start (n + H))
          (center π (n + H) e (record S π e start (n + H))) ∅ = _
        rw [hc, hp.2, greedyPath_succ]
        apply nearestUnvisited_congr_remaining
        rw [Finset.coe_empty, sdiff_empty, pathHistory_greedyPath,
          ← fresh_configuration_eq hrLocal hrInfinite]
        ext z
        simp only [mem_sdiff, mem_union]
        tauto
      refine ⟨hn, ?_⟩
      rw [← Nat.add_assoc, swept_succ, hp.2, hc]
      rw [show path S π e start (n + H + 1) =
        greedyPath (S \ swept S π e start n) (path S π e start n) (H + 1) from hn]
      rw [pathHistory, union_assoc]

/-- Fill the old history in any way. If the filled cleaner selects no point of
that history and stays inside D, it is exactly the demon's continuation. -/
theorem continuation_eq_of_fill_avoids {S filled : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (hfilled : LocallyFiniteConfiguration filled)
    (π : Policy d D E) (e : E) (start : Space d) (n H : ℕ)
    (hagree : filled \ swept S π e start n = S \ swept S π e start n)
    (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ H →
      greedyPath filled (path S π e start n) k ∉ swept S π e start n)
    (hinside : ∀ k < H, greedyPath filled (path S π e start n) k ∈ D) :
    ∀ k ≤ H, path S π e start (n + k) =
      greedyPath filled (path S π e start n) k := by
  have hi := infinite_sdiff_of_locallyFinite hlocal hinfinite
    (history_bounded (record S π e start n) n)
  have hfi : filled.Infinite := (hagree.symm ▸ hi).mono sdiff_subset
  have heq := greedyPath_erase_prefix_of_avoids hfilled hfi
    (path S π e start n) H havoid
  rw [hagree] at heq
  intro k hk
  exact (continuation_state_of_stays_inside hlocal hinfinite π e start n k
    (fun j hj => by rw [heq j (by omega)]; exact hinside j (by omega))).1.trans (heq k hk)

end Demon
end Capacity
