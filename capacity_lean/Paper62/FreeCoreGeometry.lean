import Paper62.FreeProjectedSearch
import Paper62.SpatialMonitorMass
import Paper62.StoppedLocalization
import Paper62.Exploration

/-! Transfer of the local relaxation tests in Section 5 to the full ordinary trace. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

theorem projected_mass_with_clearance (D Q : Set (Space d)) (tr : ℕ → ProtectedQuery d) (n : ℕ)
    (inside : Q ⊆ D) (clear : ∀ x ∈ Q, closedBall x 1 ⊆ closure D) :
    protectedMass D (fun i => (tr i).project D) n Q = protectedMass univ tr n Q := by
  let F := protectedHistory univ tr n
  have closed : IsClosed F := by
    rw [show F = completedSweep univ (fun i : Fin n => tr i) from (completedSweep_eq_protectedHistory ..).symm]
    exact isClosed_completedSweep ..
  have localEq : cthickening 1 (closure D ∩ F) ∩ Q = cthickening 1 F ∩ Q := by
    apply Subset.antisymm (inter_subset_inter_left _ (cthickening_subset_of_subset 1 inter_subset_right))
    rintro x ⟨near,hQ⟩
    rw [closed.cthickening_eq_biUnion_closedBall (by norm_num : (0:ℝ) ≤ 1)] at near
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp near
    exact ⟨mem_cthickening_of_dist_le x y 1 _ ⟨clear x hQ (mem_closedBall.mpr (dist_comm x y ▸ mem_closedBall.mp hxy)),hy⟩ (mem_closedBall.mp hxy),hQ⟩
  rw [protectedMass,protectedMass,project_protectedHistory (D:=univ) (subset_univ D),project_protectedCount,inter_eq_left.mpr inside]
  rw [localEq]

theorem free_core_mass (o w : Space d) {b s : ℝ} (hb : 1 ≤ b) (hw : w ∈ ball o (2*b)) (hs : s ≤ b)
    (W : Path d) (n : ℕ) :
    protectedMass (ball o (4*b)) (fun i => (freeQuery W i).project (ball o (4*b))) n (ball w s) =
      protectedMass univ (freeQuery W) n (ball w s) := by
  apply projected_mass_with_clearance
  · intro x hx
    exact mem_ball.mpr ((dist_triangle x w o).trans_lt (by linarith [mem_ball.mp hx,mem_ball.mp hw]))
  · intro x hx y hy
    apply subset_closure (mem_ball.mpr ?_)
    linarith [dist_triangle y x o,dist_triangle x w o,mem_closedBall.mp hy,mem_ball.mp hx,mem_ball.mp hw]

/-- The entire thickened full-space history through n has at most n
enlarged balls. This bound also includes all n landings. -/
theorem free_full_mass_bound (hd : 25 ≤ d) (S : Set (Space d)) (start : Space d) (N : ℕ)
    (vol : freshVolumeSum S start N ≤ 2*N) (n : ℕ) (hn : n ≤ N) (Q : Set (Space d)) :
    protectedMass univ (freeQuery (greedyPath S start)) n Q ≤ ENNReal.ofReal ((N:ℝ)*2^d*(2*N+1)+N) := by
  let W := greedyPath S start
  let F := protectedHistory univ (freeQuery W) n
  have dp : 0 < d := by omega
  let : Nonempty (Fin d) := ⟨⟨0,dp⟩⟩
  have closed : IsClosed F := by
    rw [show F = completedSweep univ (fun i : Fin n => freeQuery W i) from (completedSweep_eq_protectedHistory ..).symm]
    exact isClosed_completedSweep ..
  let r (i : ℕ) := dist (W i) (W (i+1))
  have sub : cthickening 1 F ∩ Q ⊆ ⋃ i ∈ Finset.range n, closedBall (W i) (1+r i) := by
    rintro x ⟨near,_⟩
    rw [closed.cthickening_eq_biUnion_closedBall (by norm_num : (0:ℝ) ≤ 1)] at near
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp near
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
    have yy := hy.2
    change y ∈ closedBall (W i) (min (r i) (r i)) at yy
    rw [min_self] at yy
    exact mem_iUnion₂.mpr ⟨i,hi,mem_closedBall.mpr ((dist_triangle x y _).trans (add_le_add (mem_closedBall.mp hxy) (mem_closedBall.mp yy)))⟩
  have unit := ProtectedPolicy.initial_unit_ball_volume (d:=d) hd
  have ball (i : ℕ) (hi : i ∈ Finset.range n) :
      volume (closedBall (W i) (1+r i)) ≤ ENNReal.ofReal ((2:ℝ)^d*(2*N+1)) := by
    let t := max 1 (r i)
    have tp : 0 < t := zero_lt_one.trans_le (le_max_left ..)
    have vt : volume.real (Metric.ball (W i) t) ≤ 2*N+1 := by
      rcases le_total (r i) 1 with h|h
      · rw [show t=1 from max_eq_left h,Measure.real,Measure.addHaar_ball_center volume]
        rw [Measure.real,Measure.addHaar_closedBall_eq_addHaar_ball] at unit
        linarith [Nat.cast_nonneg (α:=ℝ) N]
      · rw [show t=r i from max_eq_right h]
        have inc : stepBall S start i ⊆ sweptHistory S start N :=
          fun _ hz => Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hn),hz⟩)
        rw [freshVolumeSum_eq dp] at vol
        exact (measureReal_mono (μ:=volume) inc (sweptHistory_bounded S start N).measure_lt_top.ne).trans (by linarith)
    have comp : 1+r i ≤ 2*t := by linarith [le_max_left 1 (r i),le_max_right 1 (r i)]
    apply (measure_mono (closedBall_subset_closedBall comp)).trans
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,Measure.addHaar_ball_mul_of_pos volume _ (by norm_num : (0:ℝ)<2) t,
      finrank_euclideanSpace_fin,ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^d)]
    rw [Measure.real,Measure.addHaar_ball_center volume] at vt
    exact mul_le_mul_right (by simpa only [Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne] using ENNReal.ofReal_le_ofReal vt) _
  have thick : volume (cthickening 1 F ∩ Q) ≤ (n:ℝ≥0∞)*ENNReal.ofReal ((2:ℝ)^d*(2*N+1)) := by
    exact (measure_mono sub).trans ((measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum ball).trans_eq (by simp)))
  have cnt : protectedCount (freeQuery W) n Q ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  apply (add_le_add (thick.trans (mul_le_mul_left (Nat.cast_le.mpr hn) _)) (Nat.cast_le.mpr (cnt.trans hn))).trans_eq
  rw [ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _),show (N:ℝ)*2^d*(2*N+1)=N*(2^d*(2*N+1)) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

end Capacity.Paper62
