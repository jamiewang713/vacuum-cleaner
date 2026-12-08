import Paper62.EscapeMarkedTails

/-! Keeping the original mark through the threshold preserves a completed
record. A threshold reached before the query endpoint charges only its volume. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical
namespace Capacity.Paper62.ProtectedPolicy
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

theorem marked_record_at_threshold (π : ProtectedPolicy d D E) (mark : QueryMark d E)
    (b : (n : ℕ) → E × QueryHistory d n → ℝ) {n : ℕ} (s : E × QueryHistory d n)
    (o : QueryOutcome d) :
    let a := π.action n s
    let h := queryRecord a.1 a.2 o
    let I := markedIncrement D (π.shellTruncatedMark mark b) s h
    (((h.radius:ℝ)≤b n s) → I=markedIncrement D mark s h) ∧
      (b n s<h.radius → I=(volume.real (newlyMarked D mark s ∩ closedBall a.1 (b n s)),0)) := by
  intro a h I
  have vol := π.shellTruncatedMark_volume mark b s o
  have cen : h.center=a.1 := by cases o <;> rfl
  constructor
  · intro le
    apply Prod.ext
    · change (markedIncrement _ _ _ _).1=volume.real (newlyMarked D mark s ∩ closedBall h.center h.radius)
      rw [vol,min_eq_right le,cen]
    · cases o with
      | inr w => rfl
      | inl w =>
        change dist a.1 w≤b n s at le
        rw [π.shellTruncatedMark_count mark b s w]
        change (if w∈newlyMarked D mark s ∧ dist w a.1≤b n s then 1 else 0)=
          (newlyMarked D mark s).indicator (fun _ => 1) w
        simp only [dist_comm w a.1,le,and_true,indicator]
  · intro lt
    apply Prod.ext
    · exact vol.trans (by rw [min_eq_left lt.le])
    · cases o with
      | inr w => rfl
      | inl w =>
        change b n s<dist a.1 w at lt
        rw [π.shellTruncatedMark_count mark b s w]
        exact if_neg (fun inside => lt.not_ge ((dist_comm w a.1) ▸ inside.2))

theorem observed_radius_le_cutoff (π : ProtectedPolicy d D E) {n : ℕ}
    (s : E × QueryHistory d n) (q : Configuration d) :
    (π.observe n s.1 s.2 q).radius≤(π.action n s).2 := by
  let a := π.action n s
  change (queryRecord a.1 a.2 (protectedSearch (unseenRegion D s.2) a.1 a.2 q)).radius≤a.2
  cases he : protectedSearch (unseenRegion D s.2) a.1 a.2 q with
  | inr w => exact le_rfl
  | inl w =>
    change dist a.1 w≤(a.2:ℝ)
    simpa only [mem_closedBall,dist_comm w a.1] using (protectedSearch_hit_spec he).1.1.2.2

end Capacity.Paper62.ProtectedPolicy
