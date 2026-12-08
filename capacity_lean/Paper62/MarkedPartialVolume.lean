import Paper62.MarkedShellRecords
import Paper62.MarkedShellThreshold

/-! The page 10 marked-volume inequality, simultaneously at all completed
queries and all intermediate radii, including the count at an attained endpoint. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical
namespace Capacity.Paper62.ProtectedPolicy

theorem marked_partial_volume_tail {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (hc : Measurable cfg) (hd : 0<d) {D : Set (Space d)} (π : ProtectedPolicy d D E)
    (hD : MeasurableSet D) (hb : Bornology.IsBounded D) (ν : Measure E) [IsProbabilityMeasure ν]
    {mark : QueryMark d E} (hm : ∀ n, MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2∈mark n p.1})
    (u : ℝ) :
    (ν.prod μ) {v | ∃ (n : ℕ) (l : ℝ),
      let s := π.observedPast cfg n v
      let h := π.observe n s.1 s.2 (cfg v.2)
      l∈Icc 0 (h.radius:ℝ) ∧ u<π.markedShellExcess mark s l -
        (if l=(h.radius:ℝ) then ((markedIncrement D mark s h).2:ℝ) else 0)} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  obtain ⟨b,mb,threshold,crosses⟩ := π.marked_shell_threshold hd hD hm u
  let trimmed := π.shellTruncatedMark mark b
  have maximal := (π.marked_count_volume_tails hp hc hd hD hb ν hm mb u).1
  apply (measure_mono ?_).trans maximal
  rintro v ⟨n,l,range,excess⟩
  let S k := π.observedPast cfg k v
  let h k := π.observe k (S k).1 (S k).2 (cfg v.2)
  let T (m : QueryMark d E) k := markedTotals D m k (S k)
  have step (m : QueryMark d E) (k : ℕ) : T m (k+1)=T m k+markedIncrement D m (S k) (h k) := by
    exact markedTotals_snoc D m k v.1 (S k).2 (h k)
  have record (k : ℕ) := π.marked_record_at_threshold mark b (S k)
    (protectedSearch (unseenRegion D (S k).2) (π.action k (S k)).1 (π.action k (S k)).2 (cfg v.2))
  change ∃ k, u≤(1-Real.exp (-1))*(T trimmed k).1-(T trimmed k).2
  by_contra! below
  have full (k : ℕ) (eq : T trimmed k=T mark k) : ((h k).radius:ℝ)≤b k (S k) := by
    by_contra! lt
    have cut := (record k).2 lt
    change markedIncrement D trimmed (S k) (h k)=_ at cut
    have le : ((h k).radius:ℝ)≤(π.action k (S k)).2 := π.observed_radius_le_cutoff (S k) (cfg v.2)
    have hit := threshold k (S k) (lt.trans_le le)
    unfold markedShellExcess at hit
    have low := below (k+1)
    rw [step,eq,cut] at low
    simp only [Prod.fst_add,Prod.snd_add,Nat.add_zero] at low
    exact low.not_ge hit
  have eq (k : ℕ) : T trimmed k=T mark k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [step,step,ih]
      exact congrArg (fun p => T mark k+p) ((record k).1 (full k ih))
  change l∈Icc 0 ((h n).radius:ℝ) at range
  change u<π.markedShellExcess mark (S n) l -
    (if l=((h n).radius:ℝ) then ((markedIncrement D mark (S n) (h n)).2:ℝ) else 0) at excess
  by_cases last : l=((h n).radius:ℝ)
  · rw [if_pos last,last] at excess
    have low := below (n+1)
    rw [eq,step] at low
    have center : (h n).center=(π.action n (S n)).1 := by
      change (queryRecord _ _ (protectedSearch _ _ _ _)).center=_
      cases protectedSearch (unseenRegion D (S n).2) (π.action n (S n)).1 (π.action n (S n)).2 (cfg v.2) <;> rfl
    unfold markedShellExcess at excess
    simp only [Prod.fst_add,Prod.snd_add,Nat.cast_add,T,markedIncrement,center] at low excess
    linarith only [low,excess]
  · rw [if_neg last,sub_zero] at excess
    exact (full n (eq n)).not_gt (crosses n (S n) l _ range.1 (lt_of_le_of_ne range.2 last) excess)

end Capacity.Paper62.ProtectedPolicy
