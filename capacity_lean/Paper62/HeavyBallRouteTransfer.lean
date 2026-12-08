import Paper62.HeavyBallBrownianRoute
import Paper62.HeavyBallSourceCut

/-! Transfer the buffered Brownian route to full search balls and the frozen history. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
namespace Capacity.Paper62

private theorem away_from_exterior {d : ℕ} {z o : Space d} {R w : ℝ}
    (wp : 0≤w) (inside : dist z o+(w+1)≤R) :
    z ∉ cthickening w (ball o R)ᶜ := by
  intro hit
  obtain ⟨y,outside,near⟩ := mem_thickening_iff.mp (cthickening_subset_thickening'
    (by linarith only [wp] : 0<w+1) (by linarith only : w<w+1) _ hit)
  apply outside
  change dist y o<R
  linarith only [dist_triangle y z o,dist_comm y z,near,inside]

theorem heavy_ball_route_transfer {d N T m H : ℕ} {s R h σ C ℓ : ℝ} (sc : LargeRouteScales d N R s h T m H)
    (cp : 0<C) (lp : 0≤ℓ) (o x v : Space d) (A : Set (Space d)) (W : Path d) (f : BrownianTrajectory d)
    (e w : ℕ → ℝ) (ep : ∀ i, 0≤e i)
    (route : f ∈ heavyBallBrownianRoute v x o σ R s (2*C) T m H)
    (compare : ∀ j≤T+H, dist (W j) (v+σ • f (j:ℕ)) ≤ C*((max T j:ℕ):ℝ)^(0.48:ℝ))
    (increment : ∀ j<T+H, dist (v+σ • f (j:ℕ)) (v+σ • f (j+1:ℕ)) ≤ Real.sqrt R)
    (short : ∀ i≤T, dist (W i) (W (i+1))≤ℓ/100)
    (noHit : ∀ i ∈ Ioc T (T+H), W i ∉ cthickening (w i) (A ∩ ball o (2.7006*R)))
    (early : C*(T:ℝ)^(0.48:ℝ)≤s/8) (large : C*((T+H:ℕ):ℝ)^(0.48:ℝ)≤R/10000)
    (step : Real.sqrt R≤R/2)
    (collarWidth : ∀ i≤T+H, max ℓ (5+e i)+1≤R/10000)
    (historyWidth : ∀ i ∈ Ioc T (T+H), max ℓ (5+e i)+1 ≤ w i)
    (exitWidth : ∀ i ∈ Icc (m/2) (T+H), 5+e i+1 ≤ 3*s+C*(i:ℝ)^(0.48:ℝ)) :
    W ∈ heavyBallSourceRoute (ball o (4*R)) (ball o R) (ball x (3*s)) A x s ℓ e T m H := by
  let Y (i : ℕ) := v+σ • f i
  have err (i : ℕ) (hi : i≤T+H) : dist (W i) (Y i) ≤ R/10000 :=
    (compare i hi).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (max_le (Nat.le_add_right T H) hi)) (by norm_num : (0:ℝ)≤0.48)) cp.le).trans large)
  obtain ⟨start,outer,collar,spend,avoid⟩ := route
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    refine ⟨?_,short i hi⟩
    have error := compare i (hi.trans (Nat.le_add_right ..))
    rw [max_eq_left hi] at error
    change dist (W i) x<1.5*s
    linarith only [dist_triangle (W i) (Y i) x,start i hi,error,early,sc.testRadius]
  · intro i hi hit
    let a := max ℓ (5+e i)
    have nonneg : 0≤a := lp.trans (le_max_left ..)
    obtain ⟨z,hz,near⟩ := mem_thickening_iff.mp (cthickening_subset_thickening'
      (by linarith only [nonneg] : 0<a+1) (by linarith only : a<a+1) A hit)
    have inCollar : z ∈ ball o (2.7006*R) := by
      change dist z o<2.7006*R
      have bound : a+1≤R/10000 := collarWidth i hi.2
      linarith only [dist_triangle z (W i) o,dist_comm z (W i),near,dist_triangle (W i) (Y i) o,
        err i hi.2,collar i ⟨hi.1.le,hi.2⟩,bound,sc.radius]
    exact noHit i hi (mem_cthickening_of_dist_le _ z _ _ ⟨hz,inCollar⟩ (near.le.trans (historyWidth i hi)))
  · intro i hi y hy
    have prev : i-1<T+H := by have := hi.1; have := hi.2; omega
    have next : i-1+1=i := by have := hi.1; omega
    have diff := increment (i-1) prev
    rw [next] at diff
    change dist (Y (i-1)) (Y i)≤_ at diff
    have radius := dist_triangle4 (W (i-1)) (Y (i-1)) (Y i) (W i)
    rw [dist_comm (Y i) (W i)] at radius
    apply away_from_exterior (by linarith only [ep i])
    change dist y (W (i-1)) < _ at hy
    have ew := (le_max_right ℓ (5+e i)).trans
      (by linarith only [collarWidth i hi.2] : max ℓ (5+e i)≤R/10000-1)
    linarith only [dist_triangle y (W (i-1)) o,dist_triangle (W (i-1)) (Y (i-1)) o,
      outer (i-1) prev.le,err (i-1) prev.le,err i hi.2,diff,radius,hy,ew,step,sc.radius]
  · intro i hi hit
    have qi : m/2 ≤ i := by have := hi.1; omega
    have cmp := compare i hi.2
    rw [max_eq_right (sc.cutoff_lt_cut.le.trans qi)] at cmp
    obtain ⟨z,hz,near⟩ := mem_thickening_iff.mp (cthickening_subset_thickening' (by linarith only [ep i] : 0<5+e i+1)
      (by linarith only : 5+e i<5+e i+1) (ball x (3*s)) hit)
    rw [dist_comm (W i)] at cmp
    linarith only [avoid i ⟨qi,hi.2⟩,dist_triangle (Y i) (W i) x,dist_triangle (W i) z x,
      mem_ball.mp hz,near,cmp,exitWidth i ⟨qi,hi.2⟩]
  · intro i hi
    apply away_from_exterior (by linarith only [ep i])
    linarith only [dist_triangle (W i) (Y i) o,spend i hi,err i hi.2,
      le_max_right ℓ (5+e i),collarWidth i hi.2,sc.radius]

end Capacity.Paper62
