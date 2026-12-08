import Paper62.LargeRouteEntrance

/-! The three Brownian segments shared by the comparable-radius tests on pages 15 and 23. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62

private theorem interior_away {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R) (o x : Space d) :
    ∃ y : Space d, dist y o ≤ R/2 ∧ R/4 ≤ dist y x := by
  by_cases far : R/4 ≤ dist o x
  · exact ⟨o,by simpa using (half_pos hR).le,far⟩
  let y := o+EuclideanSpace.single (⟨0,hd⟩ : Fin d) (R/2)
  have yo : dist y o = R/2 := by simp [y,dist_eq_norm,Real.norm_of_nonneg (half_pos hR).le]
  exact ⟨y,yo.le,by linarith [dist_triangle y x o,dist_comm x o]⟩

set_option maxHeartbeats 1200000 in
theorem comparable_route_tube {K : ℝ} (hK : 1 ≤ K) :
    ∃ B : ℝ, 0<B ∧ ∀ {d N T m H : ℕ} {R s h : ℝ}, LargeRouteScales d N R s h T m H →
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (v x o : Space d) {σ : ℝ}, σ ∈ Icc 0.1 0.4 → dist x o ≤ 2.7*R →
      dist v x ≤ s+3*unitVolumeRadius d+3 → R≤K*s → ∀ p : ℕ, T<p → p<T+H →
      s≤Real.sqrt d*Real.sqrt (p-T:ℕ) → Real.sqrt d*Real.sqrt (p-T:ℕ)≤7*s →
      Real.sqrt d*Real.sqrt (T+H-p:ℕ)≤2*R →
      ENNReal.ofReal (Real.exp (-B*d)) ≤ Q {f |
        (∀ j≤T, dist (v+σ • f (j:ℕ)) x ≤ 1.25*s) ∧
        (∀ j ∈ Icc T (T+H), dist (v+σ • f (j:ℕ)) o ≤ 2.7003*R) ∧
        ∀ j ∈ Icc p (T+H), dist (v+σ • f (j:ℕ)) o ≤ 0.8*R ∧ R/5 ≤ dist (v+σ • f (j:ℕ)) x} := by
  let b := 1/(1000*K)
  have Kp : 0 < K := by linarith
  have bp : 0 < b := by dsimp [b]; positivity
  have bK : b*K = 1/1000 := by dsimp [b]; field_simp
  have bsmall : b ≤ 1/1000 := by nlinarith [mul_le_mul_of_nonneg_left hK bp.le]
  obtain ⟨B,Bp,route⟩ := brownian_three_segment_tube bp (show 0 ≤ 200+4*K by linarith)
  refine ⟨B,Bp,?_⟩
  intro d N T m H R s h sc Q hQ v x o σ band center near upper p tpast pend lower upper' stay
  obtain ⟨y,yo,yx⟩ := interior_away sc.dimension sc.radius o x
  let U := p-T
  let S := T+H-p
  have tm := tpast
  have mend := pend
  have tp : (0:ℝ≥0) < T := Nat.cast_pos.mpr sc.cutoff_pos
  have up : (0:ℝ≥0) < U := Nat.cast_pos.mpr (Nat.sub_pos_of_lt tm)
  have sp : (0:ℝ≥0) < S := Nat.cast_pos.mpr (Nat.sub_pos_of_lt mend)
  have tu : (T:ℝ≥0)+(U:ℝ≥0) = p := by exact_mod_cast Nat.add_sub_of_le tm.le
  let a := b*Real.sqrt d*Real.sqrt T
  let c := b*Real.sqrt d*Real.sqrt U
  let e := b*Real.sqrt d*Real.sqrt S
  have ap : 0 ≤ a := by dsimp [a]; positivity
  have cp : 0 ≤ c := by dsimp [c]; positivity
  have ep : 0 ≤ e := by dsimp [e]; positivity
  have au : a ≤ s/100 := by
    dsimp [a]; linarith [mul_le_mul_of_nonneg_left sc.early_upper bp.le,
      mul_le_mul_of_nonneg_right bsmall sc.testRadius.le,sc.testRadius]
  have cu : c ≤ s/100 := by
    dsimp [c,U]; linarith [mul_le_mul_of_nonneg_left upper' bp.le,
      mul_le_mul_of_nonneg_right bsmall sc.testRadius.le,sc.testRadius]
  have eu : e ≤ s/100 := by
    have bs : b*(K*s) = s/1000 := by rw [← mul_assoc,bK]; ring
    dsimp [e,S]; linarith [mul_le_mul_of_nonneg_left stay bp.le,
      mul_le_mul_of_nonneg_left upper bp.le,sc.testRadius]
  have vx : dist v x ≤ 1.2*s := by linarith [sc.start_slack]
  have target₁ : ‖x-v‖ ≤ (200+4*K)*Real.sqrt d*Real.sqrt T := by
    rw [← dist_eq_norm,dist_comm x v]
    have p := mul_nonneg (show 0 ≤ K by linarith) (mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg T))
    linarith [sc.early_lower,sc.testRadius]
  have target₂ : ‖y-x‖ ≤ (200+4*K)*Real.sqrt d*Real.sqrt U := by
    rw [← dist_eq_norm]
    have est := mul_le_mul_of_nonneg_left lower (show 0 ≤ 200+4*K by linarith)
    change _ ≤ (200+4*K)*(Real.sqrt d*Real.sqrt U) at est
    linarith [dist_triangle y o x,dist_comm o x,sc.testRadius]
  have target₃ : ‖(0:Space d)‖ ≤ (200+4*K)*Real.sqrt d*Real.sqrt S := by rw [norm_zero]; positivity
  have prob := route sc.dimension hQ T U S tp up sp band (x-v) (y-x) 0 target₁ target₂ target₃
  rw [tu] at prob
  apply prob.trans (measure_mono ?_)
  rintro f ⟨⟨first,second⟩,third⟩
  simp only [NNReal.coe_natCast] at first second third
  change f ∈ segmentTube σ T (x-v) a at first
  change trajectoryAfter T f ∈ segmentTube σ U (y-x) c at second
  change trajectoryAfter p f ∈ segmentTube σ S 0 e at third
  have vT := tube_segment_endpoint tp v x f first
  have early (j : ℕ) (hj : j ≤ T) : dist (v+σ • f (j:ℕ)) x ≤ 1.2*s+a :=
    tube_segment_position tp v x x vx (by rw [dist_self]; linarith [sc.testRadius]) f first j (Nat.cast_le.mpr hj)
  have shiftT (j : ℕ) (lo : T ≤ j) :
      dist (v+σ • f (j:ℕ)) (x+σ • trajectoryAfter T f (j-T:ℕ)) ≤ a := by
    have t := shifted_segment_error v x σ f T (j-T:ℕ)
    rw [show (T:ℝ≥0)+((j-T:ℕ):ℝ≥0)=j by exact_mod_cast Nat.add_sub_of_le lo] at t
    exact t.le.trans vT
  have mid (j : ℕ) (lo : T ≤ j) (hi : j ≤ p) : dist (v+σ • f (j:ℕ)) o ≤ 2.7*R+c+a := by
    have line := tube_segment_position up x y o center (yo.trans (by linarith [sc.radius]))
      (trajectoryAfter T f) second (j-T:ℕ) (Nat.cast_le.mpr (Nat.sub_le_sub_right hi T))
    exact (dist_triangle _ _ _).trans (add_le_add (shiftT j lo) line) |>.trans_eq (by ring)
  have atM : dist (v+σ • f (p:ℕ)) y ≤ a+c :=
    (dist_triangle _ _ _).trans (add_le_add (shiftT p tm.le) (tube_segment_endpoint up x y (trajectoryAfter T f) second))
  have late (j : ℕ) (lo : p ≤ j) (hi : j ≤ T+H) : dist (v+σ • f (j:ℕ)) y ≤ a+c+e := by
    have shift := shifted_segment_error v y σ f p (j-p:ℕ)
    rw [show (p:ℝ≥0)+((j-p:ℕ):ℝ≥0)=j by exact_mod_cast Nat.add_sub_of_le lo] at shift
    have last := third (j-p:ℕ) (Nat.cast_le.mpr (Nat.sub_le_sub_right hi p))
    have delta : dist (y+σ • trajectoryAfter p f (j-p:ℕ)) y ≤ e := by
      simpa only [dist_eq_norm,add_sub_cancel_left,smul_zero,sub_zero] using last
    exact (dist_triangle _ _ _).trans (add_le_add (shift.le.trans atM) delta)
  have collar (j : ℕ) (hjT : T ≤ j) (hj : j ≤ T+H) : dist (v+σ • f (j:ℕ)) o ≤ 2.7003*R := by
    by_cases hjm : j ≤ p
    · linarith [mid j hjT hjm,sc.radius_ratio]
    · linarith [dist_triangle (v+σ • f (j:ℕ)) y o,late j (le_of_not_ge hjm) hj,sc.radius_ratio,sc.radius]
  refine ⟨fun j hj => by linarith only [early j hj,au,sc.testRadius],fun j hj => collar j hj.1 hj.2,?_⟩
  intro j hj
  have close := late j hj.1 hj.2
  constructor
  · linarith only [dist_triangle (v+σ • f (j:ℕ)) y o,close,yo,au,cu,eu,sc.radius_ratio,sc.testRadius]
  · linarith only [dist_triangle y (v+σ • f (j:ℕ)) x,dist_comm y (v+σ • f (j:ℕ)),close,yx,au,cu,eu,sc.radius_ratio,sc.testRadius]

end Capacity.Paper62
