import Paper62.RouteFluctuations
import Paper62.SmallRouteScales
import Paper62.LastExitTest

/-! Deterministic transfer of the small Brownian route to the last-exit event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
namespace Capacity.Paper62
variable {d : ℕ}

theorem small_route_transfer {N T m H : ℕ} {s R h : ℝ} (sc : SmallRouteScales d N R s h T m H)
    (A : Set (Space d)) (o x v : Space d) (W Y : Path d) (initial : W 0 ∈ A)
    (near : dist v x ≤ s+3*unitVolumeRadius d+3)
    (compare : ∀ j ≤ T+H, dist (W j) (Y j) ≤ ((max T j:ℕ):ℝ)^(2/5:ℝ))
    (early : ∀ j ≤ T, dist (Y j) v ≤ s/4)
    (outer : ∀ j ≤ T+H, dist (Y j) o < 2*R)
    (spend : ∀ j ∈ Icc (H/2) (T+H), dist (Y j) o ≤ R-2*(R/d))
    (noReturn : ∀ j ∈ Icc m (T+H), 2*s+(j:ℝ)^(2/5:ℝ) < dist (Y j) x)
    (noHit : ∀ j ∈ Ioc T (T+H), W j ∉ A ∩ ball o (2.7006*R))
    (increment : ∀ j < T+H, dist (Y j) (Y (j+1)) ≤ Real.sqrt R) :
    W ∈ lastExitRoute (ball o (4*R)) (ball o R) (ball x (2*s)) A T m H := by
  let S := T+H
  let e := R/(4*d)
  have rp := sc.radius
  have dr : 0 < (d:ℝ) := Nat.cast_pos.mpr sc.dimension
  have d₁ : 1 ≤ (d:ℝ) := by exact_mod_cast sc.dimension
  have epos : 0 < e := by dsimp [e]; positivity
  have eq : e = (R/d)/4 := by dsimp [e]; ring
  have em : e ≤ R/4 := by rw [eq]; linarith [div_le_self rp.le d₁]
  have err (j) (hj : j ≤ S) : dist (W j) (Y j) ≤ e := by
    apply (compare j hj).trans
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (max_le (Nat.le_add_right T H) hj))
      (by norm_num : (0:ℝ) ≤ 2/5)).trans sc.final_error
  have inside := route_search_balls (o := o) sc.clearance W Y S err
    (fun j hj => (outer j hj.le).le.trans (by linarith)) increment
  refine ⟨initial,?_,?_,?_,?_,?_⟩
  · intro j hj
    have er := compare j (hj.trans (Nat.le_add_right T H))
    rw [max_eq_left hj] at er
    apply mem_ball.mpr
    linarith [dist_triangle (W j) (Y j) x,dist_triangle (Y j) v x,early j hj,sc.cutoff_error,sc.start_slack,sc.testRadius]
  · intro j hj hit
    apply noHit j hj ⟨hit,mem_ball.mpr ?_⟩
    linarith [dist_triangle (W j) (Y j) o,err j hj.2,outer j hj.2]
  · intro j hj hit
    have er := compare j hj.2
    rw [max_eq_right (sc.cutoff_le_avoidance.trans hj.1),dist_comm] at er
    linarith [dist_triangle (Y j) (W j) x,noReturn j hj,mem_ball.mp hit]
  · intro j hj
    apply mem_ball.mpr
    have er := err j hj.2
    rw [eq] at er
    linarith [dist_triangle (W j) (Y j) o,spend j hj,div_pos rp dr]
  · exact ⟨fun j hj => ⟨notMem_empty _,inside j hj⟩,fun _ _ => notMem_empty _,fun _ _ => mem_univ _⟩

end Capacity.Paper62
