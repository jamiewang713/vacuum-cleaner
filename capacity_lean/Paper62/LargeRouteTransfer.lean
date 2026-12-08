import Paper62.LargeRouteSeparated
import Paper62.SmallRouteTransfer

/-! Comparison of the large-monitor Brownian test with the search balls of the walk. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
namespace Capacity.Paper62

theorem large_route_transfer {d N T m H : ℕ} {s R h σ : ℝ} (sc : LargeRouteScales d N R s h T m H)
    (F : Set (Space d)) (o x v : Space d) (W : Path d) (f : BrownianTrajectory d) (initial : W 0 ∈ F)
    (route : f ∈ largeMonitorRoute v x o σ R s T m H)
    (compare : ∀ j ≤ T+H, dist (W j) (v+σ • f (j:ℕ)) ≤ ((max T j:ℕ):ℝ)^(2/5:ℝ))
    (noHit : ∀ j ∈ Ioc T (T+H), W j ∉ F ∩ ball o (2.7006*R))
    (increment : ∀ j < T+H, dist (v+σ • f (j:ℕ)) (v+σ • f (j+1:ℕ)) ≤ Real.sqrt R) :
    W ∈ lastExitRoute (ball o (4*R)) (ball o R) (ball x (2*s)) F T m H := by
  let Y (j : ℕ) := v+σ • f j
  have err (j : ℕ) (hj : j ≤ T+H) : dist (W j) (Y j) ≤ R/10000 :=
    (compare j hj).trans ((Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (max_le (Nat.le_add_right T H) hj))
      (by norm_num : (0:ℝ) ≤ 2/5)).trans sc.final_error)
  obtain ⟨early,outer,collar,spend,avoid⟩ := route
  have inside := route_search_balls (o := o) sc.clearance W Y (T+H) err (fun j hj => outer j hj.le) increment
  have tm := sc.cutoff_lt_cut.le.trans (Nat.div_le_self m 2)
  refine ⟨initial,?_,?_,?_,?_,?_⟩
  · intro j hj
    have er := compare j (hj.trans (Nat.le_add_right T H))
    rw [max_eq_left hj] at er
    exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith only [er,early j hj,sc.cutoff_error,sc.testRadius]))
  · intro j hj hit
    apply noHit j hj ⟨hit,mem_ball.mpr ?_⟩
    have er := err j hj.2
    change dist (W j) (v+σ • f j) ≤ _ at er
    linarith [dist_triangle (W j) (v+σ • f j) o,collar j hj,sc.radius]
  · intro j hj hit
    have er := compare j hj.2
    rw [max_eq_right (tm.trans hj.1),dist_comm] at er
    linarith [dist_triangle (v+σ • f j) (W j) x,avoid j hj,mem_ball.mp hit]
  · intro j hj
    apply mem_ball.mpr
    have er := err j hj.2
    change dist (W j) (v+σ • f j) ≤ _ at er
    linarith [dist_triangle (W j) (v+σ • f j) o,spend j hj,sc.radius]
  · exact ⟨fun j hj => ⟨notMem_empty _,inside j hj⟩,fun _ _ => notMem_empty _,fun _ _ => mem_univ _⟩

end Capacity.Paper62
