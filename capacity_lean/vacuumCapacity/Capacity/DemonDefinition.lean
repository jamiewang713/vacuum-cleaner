import Capacity.GreedyContinuation
import Capacity.PathHistory
import Capacity.GreedyMeasurability

/-!
# The outside-restart demon with persistent swept history

One clock tick is one completed search. Inside D the search center is the
current endpoint. Outside D a nonanticipating demon chooses an outside
center. Teleportation sweeps no ball. The search removes the entire existing
history from the same fixed configuration.

A record contains search centers and landing points. Future coordinates are
masked before the policy sees them. The external seed is an argument;
independence from the configuration belongs in stochastic theorems.
No relaxation or coupling estimate is a field of the definition.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped Classical

namespace Capacity
namespace Demon

abbrev Record (d : ℕ) := Path d × Path d

/-- Search centers and endpoints, with the initial position at endpoint zero. -/
def observed {d : ℕ} (n : ℕ) (r : Record d) : Record d :=
  (fun k => if k < n then r.1 k else 0, fun k => r.2 (min k n))

@[simp] theorem observed_endpoint {d : ℕ} (n : ℕ) (r : Record d) :
    (observed n r).2 n = r.2 n := by simp [observed]

theorem observed_eq_of_prefix_eq {d : ℕ} {n : ℕ} {r s : Record d}
    (hc : ∀ k < n, r.1 k = s.1 k)
    (hx : ∀ k ≤ n, r.2 k = s.2 k) : observed n r = observed n s := by
  apply Prod.ext
  · funext k
    by_cases hk : k < n <;> simp [observed, hk, hc k]
  · funext k
    exact hx (min k n) (min_le_right _ _)

theorem measurable_observed {d : ℕ} (n : ℕ) :
    Measurable (observed (d := d) n) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro k
    by_cases hk : k < n
    · simpa [observed, hk, Function.comp_def] using (measurable_pi_apply k).comp measurable_fst
    · simpa [observed, hk] using
        (measurable_const : Measurable (fun _ : Record d => (0 : Space d)))
  · exact measurable_pi_lambda _ (fun k =>
      (measurable_pi_apply (min k n)).comp measurable_snd)

/-- The full swept set, including balls centered outside the domain. -/
def history {d : ℕ} (r : Record d) : ℕ → Set (Space d)
  | 0 => {r.2 0}
  | n + 1 => history r n ∪
      ({r.2 (n + 1)} ∪ ({r.1 n} ∪ ball (r.1 n) (dist (r.1 n) (r.2 (n + 1)))))

theorem history_current_mem {d : ℕ} (r : Record d) (n : ℕ) :
    r.2 n ∈ history r n := by
  cases n with
  | zero => exact mem_singleton _
  | succ n => exact Or.inr (Or.inl (mem_singleton _))

theorem history_mono {d : ℕ} (r : Record d) : Monotone (history r) := by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_union_left

theorem history_bounded {d : ℕ} (r : Record d) (n : ℕ) :
    Bornology.IsBounded (history r n) := by
  induction n with
  | zero => exact (finite_singleton _).isBounded
  | succ n ih =>
      exact ih.union ((finite_singleton _).isBounded.union
        ((finite_singleton _).isBounded.union isBounded_ball))

theorem history_measurableSet {d : ℕ} (r : Record d) (n : ℕ) :
    MeasurableSet (history r n) := by
  induction n with
  | zero => exact measurableSet_singleton _
  | succ n ih =>
      exact ih.union ((measurableSet_singleton _).union
        ((measurableSet_singleton _).union isOpen_ball.measurableSet))

theorem history_congr {d : ℕ} {r s : Record d} {n : ℕ}
    (hc : ∀ k < n, r.1 k = s.1 k)
    (hx : ∀ k ≤ n, r.2 k = s.2 k) : history r n = history s n := by
  induction n with
  | zero => simp [history, hx 0 le_rfl]
  | succ n ih =>
      rw [history, history, ih (fun k hk => hc k (by omega))
        (fun k hk => hx k (by omega)), hc n (by omega),
        hx (n + 1) le_rfl]

theorem measurableSet_mem_history {d : ℕ} (n : ℕ) :
    MeasurableSet {p : Record d × Space d | p.2 ∈ history p.1 n} := by
  induction n with
  | zero =>
      exact measurableSet_eq_fun measurable_snd
        (((measurable_pi_apply 0).comp measurable_snd).comp measurable_fst)
  | succ n ih =>
      have hc : Measurable (fun p : Record d × Space d => p.1.1 n) := by fun_prop
      have hx : Measurable (fun p : Record d × Space d => p.1.2 (n + 1)) := by fun_prop
      exact ih.union ((measurableSet_eq_fun measurable_snd hx).union
        ((measurableSet_eq_fun measurable_snd hc).union
          (measurableSet_lt (measurable_snd.dist hc) (hc.dist hx))))

theorem measurable_local_history_volume {d : ℕ} (n : ℕ)
    {A : Set (Space d)} (hA : MeasurableSet A) :
    Measurable (fun r : Record d => volume (history r n ∩ A)) :=
  measurable_measure_prodMk_left
    ((measurableSet_mem_history n).inter (hA.preimage measurable_snd))

/-- A measurable policy is evaluated only on the masked record. -/
structure Policy (d : ℕ) (D : Set (Space d)) (E : Type*) [MeasurableSpace E] where
  restart : ℕ → E × Record d → Space d
  measurable_restart : ∀ n, Measurable (restart n)
  outside : ∀ n e r, r.2 n ∉ D → restart n (e, r) ∉ D

variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def center (π : Policy d D E) (n : ℕ) (e : E) (r : Record d) : Space d :=
  if r.2 n ∈ D then r.2 n else π.restart n (e, observed n r)

theorem center_inside (π : Policy d D E) (n : ℕ) (e : E) (r : Record d)
    (hx : r.2 n ∈ D) : center π n e r = r.2 n := by simp [center, hx]

theorem center_outside (π : Policy d D E) (n : ℕ) (e : E) (r : Record d)
    (hx : r.2 n ∉ D) : center π n e r ∉ D := by
  simp only [center, if_neg hx]
  exact π.outside n e (observed n r) (by simpa using hx)

theorem center_congr (π : Policy d D E) {n : ℕ} (e : E) {r s : Record d}
    (hc : ∀ k < n, r.1 k = s.1 k)
    (hx : ∀ k ≤ n, r.2 k = s.2 k) : center π n e r = center π n e s := by
  simp only [center, hx n le_rfl, observed_eq_of_prefix_eq hc hx]

/-- Searches use the same configuration with the full accumulated history removed. -/
def next (S : Set (Space d)) (π : Policy d D E) (n : ℕ) (e : E)
    (r : Record d) : Space d :=
  nearestUnvisited (S \ history r n) (center π n e r) ∅

def advance (S : Set (Space d)) (π : Policy d D E) (n : ℕ) (e : E)
    (r : Record d) : Record d :=
  (Function.update r.1 n (center π n e r),
    Function.update r.2 (n + 1) (next S π n e r))

def record (S : Set (Space d)) (π : Policy d D E) (e : E) (start : Space d) :
    ℕ → Record d
  | 0 => (fun _ => start, fun _ => start)
  | n + 1 => advance S π n e (record S π e start n)

def path (S : Set (Space d)) (π : Policy d D E) (e : E) (start : Space d) : Path d :=
  fun n => (record S π e start n).2 n

def swept (S : Set (Space d)) (π : Policy d D E) (e : E) (start : Space d)
    (n : ℕ) : Set (Space d) := history (record S π e start n) n

@[simp] theorem path_zero (S : Set (Space d)) (π : Policy d D E) (e : E)
    (start : Space d) : path S π e start 0 = start := rfl

theorem record_succ_center (S : Set (Space d)) (π : Policy d D E) (e : E)
    (start : Space d) (n : ℕ) :
    (record S π e start (n + 1)).1 n = center π n e (record S π e start n) := by
  simp [record, advance]

theorem path_succ (S : Set (Space d)) (π : Policy d D E) (e : E)
    (start : Space d) (n : ℕ) :
    path S π e start (n + 1) = next S π n e (record S π e start n) := by
  simp [path, record, advance]

theorem advance_history_prefix (S : Set (Space d)) (π : Policy d D E)
    (n : ℕ) (e : E) (r : Record d) :
    history (advance S π n e r) n = history r n := by
  apply history_congr
  · intro k hk
    simp [advance, Function.update_of_ne (show k ≠ n by omega)]
  · intro k hk
    simp [advance, Function.update_of_ne (show k ≠ n + 1 by omega)]

theorem swept_succ (S : Set (Space d)) (π : Policy d D E) (e : E)
    (start : Space d) (n : ℕ) :
    swept S π e start (n + 1) = swept S π e start n ∪
      ({path S π e start (n + 1)} ∪
        ({center π n e (record S π e start n)} ∪
          ball (center π n e (record S π e start n))
            (dist (center π n e (record S π e start n)) (path S π e start (n + 1))))) := by
  change history (advance S π n e (record S π e start n)) (n + 1) = _
  rw [history, advance_history_prefix]
  simp only [advance, Function.update_self]
  rw [path_succ]
  rfl

theorem swept_mono (S : Set (Space d)) (π : Policy d D E) (e : E)
    (start : Space d) : Monotone (swept S π e start) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [swept_succ]
  exact subset_union_left

theorem path_mem_swept (S : Set (Space d)) (π : Policy d D E) (e : E)
    (start : Space d) (n : ℕ) : path S π e start n ∈ swept S π e start n :=
  history_current_mem _ _

theorem next_spec {S : Set (Space d)} (hlocal : LocallyFiniteConfiguration S)
    (hinfinite : S.Infinite) (π : Policy d D E) (n : ℕ) (e : E) (r : Record d) :
    next S π n e r ∈ S \ history r n ∧
      ∀ y ∈ S \ history r n, dist (center π n e r) (next S π n e r) ≤
        dist (center π n e r) y := by
  have hi := infinite_sdiff_of_locallyFinite hlocal hinfinite (history_bounded r n)
  simpa only [next, Finset.coe_empty, sdiff_empty] using
    nearestUnvisited_spec (hlocal.mono sdiff_subset) hi (center π n e r) ∅

theorem next_ball_fresh_empty {S : Set (Space d)} (hlocal : LocallyFiniteConfiguration S)
    (hinfinite : S.Infinite) (π : Policy d D E) (n : ℕ) (e : E) (r : Record d) :
    Disjoint S (ball (center π n e r) (dist (center π n e r) (next S π n e r)) \
      history r n) := by
  apply Set.disjoint_left.mpr
  intro y hy hyball
  have hmin := (next_spec hlocal hinfinite π n e r).2 y ⟨hy, hyball.2⟩
  have hlt : dist (center π n e r) y <
      dist (center π n e r) (next S π n e r) := by
    simpa only [mem_ball, dist_comm] using hyball.1
  exact (not_lt_of_ge hmin) hlt

theorem path_succ_fresh {S : Set (Space d)} (hlocal : LocallyFiniteConfiguration S)
    (hinfinite : S.Infinite) (π : Policy d D E) (e : E) (start : Space d) (n : ℕ) :
    path S π e start (n + 1) ∈ S \ swept S π e start n := by
  rw [path_succ]
  exact (next_spec hlocal hinfinite π n e _).1

theorem path_injective {S : Set (Space d)} (hlocal : LocallyFiniteConfiguration S)
    (hinfinite : S.Infinite) (π : Policy d D E) (e : E) (start : Space d) :
    Function.Injective (path S π e start) := by
  have hne : ∀ i j : ℕ, i < j → path S π e start i ≠ path S π e start j := by
    intro i j hij heq
    cases j with
    | zero => omega
    | succ j =>
        have hf := (path_succ_fresh hlocal hinfinite π e start j).2
        apply hf
        rw [← heq]
        exact swept_mono S π e start (by omega) (path_mem_swept S π e start i)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hne i j hij h)
  · exact hij
  · exact False.elim (hne j i hij h.symm)

end Demon
end Capacity
