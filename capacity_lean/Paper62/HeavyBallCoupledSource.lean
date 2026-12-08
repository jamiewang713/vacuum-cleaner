import Paper62.HeavyBallRouteTransfer

/-! Probability transfer for the original walk and Brownian source test at the same cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
namespace Capacity.Paper62

theorem heavy_ball_source_on_coupling {d N T m H : ℕ} {s R h σ C ℓ δ g : ℝ} (sc : LargeRouteScales d N R s h T m H)
    (cp : 0<C) (lp : 0≤ℓ) (o x v : Space d) (A : Set (Space d)) (e w : ℕ → ℝ) (ep : ∀ i, 0≤e i)
    {X : Type*} [MeasurableSpace X] (M : Measure X) [IsProbabilityMeasure M] (W : X → Path d) (V : X → BrownianTrajectory d)
    (good : g≤M.real {z | V z ∈ heavyBallBrownianRoute v x o σ R s (2*C) T m H})
    (approx : M.real {z | ∃ j≤T+H, C*((max T j:ℕ):ℝ)^(0.48:ℝ)<dist (W z j) (v+σ • V z (j:ℕ))}≤δ)
    (increment : M.real {z | ∃ j<T+H, Real.sqrt R < ‖σ • (V z (j+1:ℕ)-V z (j:ℕ))‖}≤δ)
    (jumps : M.real {z | ∃ i≤T, ℓ/100<dist (W z i) (W z (i+1))}≤δ)
    (hit : M.real {z | ∃ i ∈ Finset.Ioc T (T+H), W z i ∈ cthickening (w i) (A ∩ ball o (2.7006*R))}≤δ)
    (early : C*(T:ℝ)^(0.48:ℝ)≤s/8) (large : C*((T+H:ℕ):ℝ)^(0.48:ℝ)≤R/10000)
    (step : Real.sqrt R≤R/2) (collar : ∀ i≤T+H, max ℓ (5+e i)+1≤R/10000)
    (history : ∀ i ∈ Ioc T (T+H), max ℓ (5+e i)+1≤w i)
    (exit : ∀ i ∈ Icc (m/2) (T+H), 5+e i+1≤3*s+C*(i:ℝ)^(0.48:ℝ)) :
    g-4*δ ≤ M.real {z | W z ∈ heavyBallSourceRoute (ball o (4*R)) (ball o R) (ball x (3*s)) A x s ℓ e T m H} := by
  let G := {z | V z ∈ heavyBallBrownianRoute v x o σ R s (2*C) T m H}
  let E := {z | ∃ j≤T+H, C*((max T j:ℕ):ℝ)^(0.48:ℝ)<dist (W z j) (v+σ • V z (j:ℕ))}
  let F := {z | ∃ j<T+H, Real.sqrt R < ‖σ • (V z (j+1:ℕ)-V z (j:ℕ))‖}
  let J := {z | ∃ i≤T, ℓ/100<dist (W z i) (W z (i+1))}
  let A' := {z | ∃ i ∈ Finset.Ioc T (T+H), W z i ∈ cthickening (w i) (A ∩ ball o (2.7006*R))}
  let S := {z | W z ∈ heavyBallSourceRoute (ball o (4*R)) (ball o R) (ball x (3*s)) A x s ℓ e T m H}
  have sub : G \ (E ∪ F ∪ J ∪ A') ⊆ S := by
    rintro z ⟨route,clean⟩
    apply heavy_ball_route_transfer sc cp lp o x v A (W z) (V z) e w ep route _ _ _ _ early large step collar history exit
    · intro j hj
      exact le_of_not_gt fun h => clean (Or.inl (Or.inl (Or.inl ⟨j,hj,h⟩)))
    · intro j hj
      have h : ‖σ • (V z (j+1:ℕ)-V z (j:ℕ))‖ ≤ Real.sqrt R :=
        le_of_not_gt fun fail => clean (Or.inl (Or.inl (Or.inr ⟨j,hj,fail⟩)))
      rwa [dist_add_left,dist_comm,dist_eq_norm,← smul_sub]
    · intro i hi
      exact le_of_not_gt fun h => clean (Or.inl (Or.inr ⟨i,hi,h⟩))
    · intro i hi h
      exact clean (Or.inr ⟨i,Finset.mem_Ioc.mpr hi,h⟩)
  change g≤M.real G at good
  change M.real E≤δ at approx
  change M.real F≤δ at increment
  change M.real J≤δ at jumps
  change M.real A'≤δ at hit
  have cost : M.real (E ∪ F ∪ J ∪ A') ≤ 4*δ := by
    linarith only [approx,increment,jumps,hit,measureReal_union_le (μ:=M) E F,
      measureReal_union_le (μ:=M) (E ∪ F) J,measureReal_union_le (μ:=M) (E ∪ F ∪ J) A']
  apply le_trans _ (measureReal_mono (μ:=M) sub (measure_ne_top M _))
  linarith only [good,cost,le_measureReal_sdiff (μ:=M) (s₁:=G) (s₂:=E ∪ F ∪ J ∪ A') (measure_ne_top M _)]

end Capacity.Paper62
