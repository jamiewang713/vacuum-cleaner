import Capacity.MarkedRadialThreshold
import Capacity.NonheavyBoundary
import Mathlib.Topology.Order.Compact

/-! Continuity of the thickened swept volume during one radial reveal.
The partial history is a deterministic interpolation of an existing path,
not a replacement for the discrete model or an asserted stopping convention.
Its terminal thickening agrees exactly with the next completed history.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Topology Classical
namespace Capacity

/-- Radius zero is the completed prefix; positive radii reveal a closed ball
about its current point. Negative radii are clamped only to give a continuous
extension on the real line. -/
def partialSweepHistory {d : ℕ} (v : Path d) (n : ℕ) (s : ℝ) : Set (Space d) :=
  pathHistory v n ∪ closedBall (v n) (max s 0)

theorem partialSweepHistory_zero {d : ℕ} (v : Path d) (n : ℕ) :
    partialSweepHistory v n 0 = pathHistory v n := by
  simp only [partialSweepHistory, max_self, closedBall_zero]
  exact union_eq_left.mpr (singleton_subset_iff.mpr (pathHistory_current_mem v n))

theorem cthickening_partialSweepHistory {d : ℕ} (v : Path d) (n : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    cthickening b (partialSweepHistory v n s) =
      cthickening b (pathHistory v n) ∪ closedBall (v n) (b + max s 0) := by
  rw [partialSweepHistory, cthickening_union, cthickening_closedBall hb (le_max_right _ _)]

theorem closure_pathHistory_succ_eq_closedBall {d : ℕ} (v : Path d) (n : ℕ) :
    closure (pathHistory v (n + 1)) =
      closure (pathHistory v n) ∪ closedBall (v n) (dist (v n) (v (n + 1))) := by
  simp only [pathHistory, closure_union, closure_singleton]
  by_cases hzero : dist (v n) (v (n + 1)) = 0
  · have heq : v (n + 1) = v n := (dist_eq_zero.mp hzero).symm
    simp [heq]
  · rw [closure_ball _ hzero]
    rw [union_eq_right.mpr (singleton_subset_iff.mpr (mem_closedBall_self dist_nonneg))]
    rw [union_eq_right.mpr (singleton_subset_iff.mpr ?_)]
    exact mem_closedBall.mpr (by rw [dist_comm])

/-- This is exact equality of thickenings, not just equality of raw volumes. -/
theorem cthickening_partialSweepHistory_end {d : ℕ} (v : Path d) (n : ℕ) (b : ℝ) :
    cthickening b (partialSweepHistory v n (dist (v n) (v (n + 1)))) =
      cthickening b (pathHistory v (n + 1)) := by
  rw [← cthickening_closure (s := pathHistory v (n + 1)),
    closure_pathHistory_succ_eq_closedBall, cthickening_union, cthickening_closure]
  simp only [partialSweepHistory, max_eq_left dist_nonneg, cthickening_union]

theorem thickened_partialSweep_volume_increment {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (x : Space d) (ρ s : ℝ) :
    volume (cthickening b (partialSweepHistory v n s) ∩ ball x ρ) =
      volume (cthickening b (pathHistory v n) ∩ ball x ρ) +
      volume (ball (v n) (b + max s 0) ∩
        (ball x ρ \ cthickening b (pathHistory v n))) := by
  rw [cthickening_partialSweepHistory v n hb]
  have hset :
      (cthickening b (pathHistory v n) ∪ closedBall (v n) (b + max s 0)) ∩ ball x ρ =
      (cthickening b (pathHistory v n) ∩ ball x ρ) ∪
        (closedBall (v n) (b + max s 0) ∩ (ball x ρ \ cthickening b (pathHistory v n))) := by
    ext z
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    tauto
  rw [hset, measure_union, marked_closedBall_volume_eq_ball hd]
  · exact disjoint_left.mpr (fun z hz hy => hy.2.2 hz.1)
  · exact measurableSet_closedBall.inter
      (measurableSet_ball.diff isClosed_cthickening.measurableSet)

/-- The completed sweep adds precisely the part of its enlarged ball outside
the old thickening. A first discrete crossing can therefore overshoot. -/
theorem thickened_completedSweep_volume_increment {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (x : Space d) (ρ : ℝ) :
    volume (cthickening b (pathHistory v (n + 1)) ∩ ball x ρ) =
      volume (cthickening b (pathHistory v n) ∩ ball x ρ) +
      volume (ball (v n) (b + dist (v n) (v (n + 1))) ∩
        (ball x ρ \ cthickening b (pathHistory v n))) := by
  simpa only [cthickening_partialSweepHistory_end, max_eq_left dist_nonneg] using
    thickened_partialSweep_volume_increment hd v n hb x ρ (dist (v n) (v (n + 1)))

theorem thickened_completedSweep_volume_le {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (x : Space d) (ρ : ℝ) :
    volume (cthickening b (pathHistory v (n + 1)) ∩ ball x ρ) ≤
      volume (cthickening b (pathHistory v n) ∩ ball x ρ) +
      volume (ball (v n) (b + dist (v n) (v (n + 1)))) := by
  rw [thickened_completedSweep_volume_increment hd v n hb]
  have hi : volume (ball (v n) (b + dist (v n) (v (n + 1))) ∩
      (ball x ρ \ cthickening b (pathHistory v n))) ≤
      volume (ball (v n) (b + dist (v n) (v (n + 1)))) := measure_mono inter_subset_left
  exact add_le_add le_rfl hi

theorem continuous_thickened_partialSweep_volume {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (x : Space d) (ρ : ℝ) :
    Continuous (fun s : ℝ =>
      volume (cthickening b (partialSweepHistory v n s) ∩ ball x ρ)) := by
  let A := cthickening b (pathHistory v n)
  let M := ball x ρ \ A
  have hM : MeasurableSet M := measurableSet_ball.diff isClosed_cthickening.measurableSet
  simp_rw [thickened_partialSweep_volume_increment hd v n hb]
  exact continuous_const.add ((continuous_marked_ball_volume hd (v n) hM).comp
    (continuous_const.add (continuous_id.max continuous_const)))

/-- Every tested ball retains the non-strict bound at a positive radial
boundary if it was strictly below its threshold at every earlier radius.
No compactness or countability of the family of tested balls is needed. -/
theorem thickened_partialSweep_boundary_le {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (x : Space d) (ρ : ℝ) (H : ℝ≥0∞) {s : ℝ} (hs : 0 < s)
    (hbefore : ∀ t ∈ Ico (0 : ℝ) s,
      volume (cthickening b (partialSweepHistory v n t) ∩ ball x ρ) < H) :
    volume (cthickening b (partialSweepHistory v n s) ∩ ball x ρ) ≤ H := by
  apply le_on_closure (fun t ht => (hbefore t ht).le)
    (continuous_thickened_partialSweep_volume hd v n hb x ρ).continuousOn
    continuousOn_const
  rw [closure_Ico hs.ne]
  exact ⟨hs.le, le_rfl⟩

/-- If one test ball becomes heavy during a completed step, its thickened
volume attains the threshold at a least, strictly positive reveal radius.
This includes equality at the completed step and needs no probability input. -/
theorem exists_first_thickened_sweep_crossing {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (x : Space d) (ρ : ℝ) (H : ℝ≥0∞)
    (hstart : volume (cthickening b (pathHistory v n) ∩ ball x ρ) < H)
    (hend : H ≤ volume (cthickening b (pathHistory v (n + 1)) ∩ ball x ρ)) :
    ∃ s ∈ Ioc (0 : ℝ) (dist (v n) (v (n + 1))),
      volume (cthickening b (partialSweepHistory v n s) ∩ ball x ρ) = H ∧
      ∀ t ∈ Ico (0 : ℝ) s,
        volume (cthickening b (partialSweepHistory v n t) ∩ ball x ρ) < H := by
  let f := fun s : ℝ => volume (cthickening b (partialSweepHistory v n s) ∩ ball x ρ)
  let hit := Icc (0 : ℝ) (dist (v n) (v (n + 1))) ∩ {s | H ≤ f s}
  have hf : Continuous f := continuous_thickened_partialSweep_volume hd v n hb x ρ
  have hc : IsCompact hit := isCompact_Icc.inter_right (isClosed_le continuous_const hf)
  have hne : hit.Nonempty := by
    refine ⟨dist (v n) (v (n + 1)), ⟨dist_nonneg, le_rfl⟩, ?_⟩
    change H ≤ f (dist (v n) (v (n + 1)))
    simpa only [f, cthickening_partialSweepHistory_end] using hend
  obtain ⟨s, hs⟩ := hc.exists_isLeast hne
  have hspos : 0 < s := by
    by_contra h
    have heq : s = 0 := le_antisymm (not_lt.mp h) hs.1.1.1
    have hle := hs.1.2
    change H ≤ f s at hle
    simp only [heq, f, partialSweepHistory_zero] at hle
    exact (not_le_of_gt hstart) hle
  have hbefore : ∀ t ∈ Ico (0 : ℝ) s, f t < H := by
    intro t ht
    apply lt_of_not_ge
    intro hle
    have hmin := hs.2 ⟨⟨ht.1, ht.2.le.trans hs.1.1.2⟩, hle⟩
    exact (not_le_of_gt ht.2) hmin
  refine ⟨s, ⟨hspos, hs.1.1.2⟩, ?_, hbefore⟩
  exact le_antisymm (thickened_partialSweep_boundary_le hd v n hb x ρ H hspos hbefore) hs.1.2

/-- If a family of tests has a first attained heavy radius, then every test
has volume at most its threshold there. Existence of a first hit for an
arbitrary uncountable family is not asserted by this deterministic theorem. -/
theorem thickened_sweep_first_family_hit_le {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (tests : Set (Space d × ℝ)) (H : ℝ → ℝ≥0∞)
    (hstart : ∀ q ∈ tests,
      volume (cthickening b (pathHistory v n) ∩ ball q.1 q.2) < H q.2)
    {s : ℝ}
    (hfirst : IsLeast {t : ℝ | 0 ≤ t ∧ ∃ q ∈ tests,
      H q.2 ≤ volume (cthickening b (partialSweepHistory v n t) ∩ ball q.1 q.2)} s) :
    ∀ q ∈ tests,
      volume (cthickening b (partialSweepHistory v n s) ∩ ball q.1 q.2) ≤ H q.2 := by
  have hspos : 0 < s := by
    by_contra h
    have heq : s = 0 := le_antisymm (not_lt.mp h) hfirst.1.1
    obtain ⟨q, hq, hle⟩ := hfirst.1.2
    rw [heq, partialSweepHistory_zero] at hle
    exact (not_le_of_gt (hstart q hq)) hle
  intro q hq
  apply thickened_partialSweep_boundary_le hd v n hb q.1 q.2 (H q.2) hspos
  intro t ht
  apply lt_of_not_ge
  intro hle
  exact (not_le_of_gt ht.2) (hfirst.2 ⟨ht.1, q, hq, hle⟩)

namespace Parameters

/-- The analytic geometric condition follows at a partial-reveal boundary
from earlier non-heaviness at precisely the radii it tests. This theorem
does not assert that the manuscript's induction clock is such a boundary. -/
theorem centerVolumeBound_partialSweep_boundary {d : ℕ} (p : Parameters d)
    (hd : 0 < d) (v : Path d) (n : ℕ) {s : ℝ} (hs : 0 < s)
    (hbefore : ∀ t ∈ Ico (0 : ℝ) s, ∀ ρ : ℝ, 2 * p.r ≤ ρ →
      ¬ HeavyIn (inductionHeavyThreshold d) (partialSweepHistory v n t) p.x ρ) :
    p.centerVolumeBound (partialSweepHistory v n s) := by
  intro ρ hρ
  apply thickened_partialSweep_boundary_le hd v n (Real.sqrt_nonneg _) p.x ρ _ hs
  exact fun t ht => lt_of_not_ge (hbefore t ht ρ hρ)

end Parameters
end Capacity
