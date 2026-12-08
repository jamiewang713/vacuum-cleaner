import Paper62.EscapeTrialRecords

/-! The deterministic continuation after a finite prefix in Proposition 7.2. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical NNReal
namespace Capacity.Paper62.ProtectedPolicy
variable {d : ℕ} {E : Type*} [MeasurableSpace E] {D : Set (Space d)}

def missHistory (π : ProtectedPolicy d D E) (n : ℕ) (p : E × QueryHistory d n) :
    (k : ℕ) → QueryHistory d k
  | 0 => Fin.elim0
  | k+1 =>
    let h := π.missHistory n p k
    let a := π.action k (p.1,h)
    Fin.snoc h (if lt : k < n then p.2 ⟨k,lt⟩ else queryRecord a.1 a.2 (.inr ()))

def missPath (π : ProtectedPolicy d D E) (n : ℕ) (p : E × QueryHistory d n) (k : ℕ) :=
  π.missHistory n p (k+1) (Fin.last k)

theorem measurable_missPath (π : ProtectedPolicy d D E) (n : ℕ) : Measurable (π.missPath n) := by
  have hist (k : ℕ) : Measurable (fun p => π.missHistory n p k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      simp only [missHistory]
      apply measurable_snoc_history ih
      split_ifs with lt
      · exact (measurable_pi_apply (⟨k,lt⟩ : Fin n)).comp measurable_snd
      · have ma := (π.measurable_action k).comp (measurable_fst.prodMk ih)
        exact ProtectedQuery.measurable_record ma.fst ma.snd measurable_const
  exact measurable_pi_lambda _ fun k => (measurable_pi_apply (Fin.last k)).comp (hist (k+1))

private theorem search_miss (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (k : ℕ)
    (hm : (π.queryTrace e q k).discovery = none) :
    let h := π.history e q k
    let a := π.action k (e,h)
    protectedSearch (unseenRegion D h) a.1 a.2 q = .inr () := by
  simp only [queryTrace,observe] at hm
  dsimp only
  cases eq : protectedSearch (unseenRegion D (π.history e q k))
      (π.action k (e,π.history e q k)).1 (π.action k (e,π.history e q k)).2 q with
  | inl w => simp [eq,queryRecord] at hm
  | inr u => cases u; rfl

theorem miss_action (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (k : ℕ)
    (hm : (π.queryTrace e q k).discovery = none) :
    ((π.queryTrace e q k).center,(π.queryTrace e q k).radius) = π.action k (e,π.history e q k) := by
  have miss := π.search_miss e q k hm
  dsimp only at miss
  simp only [queryTrace,observe,miss,queryRecord]

theorem missPath_of_no_discoveries (π : ProtectedPolicy d D E) (n : ℕ) (e : E) (q : Configuration d)
    (hm : ∀ k ≥ n, (π.queryTrace e q k).discovery = none) :
    π.missPath n (e,π.history e q n) = π.queryTrace e q := by
  have eq (k : ℕ) : π.missHistory n (e,π.history e q n) k = π.history e q k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [missHistory,ih]
      by_cases lt : k < n
      · simp only [dif_pos lt,history_apply_trace]
        rfl
      · rw [dif_neg lt]
        have miss := π.search_miss e q k (hm k (le_of_not_gt lt))
        dsimp only at miss
        rw [history,observe]
        simp only [miss]
  funext k
  rw [missPath,eq,history_apply_trace,Fin.val_last]

theorem disjoint_of_no_discoveries (π : ProtectedPolicy d D E) (n : ℕ) (e : E) (q : Configuration d)
    (hm : ∀ k ≥ n, (π.queryTrace e q k).discovery = none) :
    Disjoint q.1 (unseenRegion D (π.history e q n) ∩
      (⋃ k ≥ n, closedBall (π.queryTrace e q k).center (π.queryTrace e q k).radius)) := by
  refine Set.disjoint_left.mpr ?_
  rintro z hz ⟨hu,hb⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hb
  obtain ⟨nk,zk⟩ := mem_iUnion.mp hk
  have fresh (j : ℕ) (nj : n ≤ j) : z ∈ unseenRegion D (π.history e q j) := by
    induction j, nj using Nat.le_induction with
    | base => exact hu
    | succ j nj ih =>
      have miss := π.search_miss e q j (hm j nj)
      dsimp only at miss
      rw [history,unseenRegion_snoc]
      refine ⟨ih,?_⟩
      simp only [observe,miss,queryRecord]
      exact fun h => Set.disjoint_left.mp ((protectedSearch_none_iff _ _ _ _).mp miss) hz ⟨ih,h⟩
  have miss := π.search_miss e q k (hm k nk)
  dsimp only at miss
  simp only [queryTrace,observe,miss,queryRecord] at zk
  exact Set.disjoint_left.mp ((protectedSearch_none_iff _ _ _ _).mp miss) hz ⟨fresh k nk,zk⟩
end Capacity.Paper62.ProtectedPolicy
