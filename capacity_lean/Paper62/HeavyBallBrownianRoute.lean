import Paper62.HeavyBallRemoteRoute
import Paper62.ComparableRouteTube
import Paper62.LargeRouteSeparated

/-! The buffered Brownian source test in both radius ranges of Proposition 6.3. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal
namespace Capacity.Paper62

def heavyBallBrownianRoute {d : ℕ} (v x o : Space d) (σ R s C : ℝ) (T m H : ℕ) : Set (BrownianTrajectory d) :=
  {f | (∀ j≤T, dist (v+σ • f (j:ℕ)) x≤1.25*s) ∧
    (∀ j≤T+H, dist (v+σ • f (j:ℕ)) o≤3*R) ∧
    (∀ j ∈ Icc T (T+H), dist (v+σ • f (j:ℕ)) o≤2.7003*R) ∧
    (∀ j ∈ Icc ((2*H+4)/5) (T+H), dist (v+σ • f (j:ℕ)) o≤0.9*R) ∧
    ∀ j ∈ Icc (m/2) (T+H), 6*s+C*(j:ℝ)^(0.48:ℝ)<dist (v+σ • f (j:ℕ)) x}

theorem measurableSet_heavyBallBrownianRoute {d : ℕ} (v x o : Space d) (σ R s C : ℝ) (T m H : ℕ) :
    MeasurableSet (heavyBallBrownianRoute v x o σ R s C T m H) := by
  simp only [heavyBallBrownianRoute,ofPred_and,ofPred_forall]
  have ev (j : ℕ) : Measurable (fun f : BrownianTrajectory d => v+σ • f (j:ℕ)) :=
    measurable_const.add ((measurable_trajectory_eval j).const_smul σ)
  repeat' apply MeasurableSet.inter
  all_goals apply MeasurableSet.iInter; intro j; apply MeasurableSet.iInter; intro _
  all_goals first | exact measurableSet_le ((ev j).dist measurable_const) measurable_const
                  | exact measurableSet_lt measurable_const ((ev j).dist measurable_const)

private theorem heavy_ball_separated_route :
    ∃ B M : ℝ, 0<B ∧ 8≤M ∧ ∀ h C : ℝ, 0<h → 0<C → ∀ᶠ d : ℕ in atTop,
      ∀ {N T m H : ℕ} {R s : ℝ}, LargeRouteScales d N R s h T m H →
      let q := m/2
      let k := (2*H+4)/5
      q<k → k<T+H → R/2≤Real.sqrt d*Real.sqrt (k-q:ℕ) →
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (v x o : Space d) {σ : ℝ}, σ ∈ Icc 0.1 0.4 → dist x o≤2.7*R →
      dist v x≤s+3*unitVolumeRadius d+3 → Real.exp (h*d)≤s → (M+4)*s≤R/10000 →
      Real.sqrt d*Real.sqrt (k-q:ℕ)≤2*R → Real.sqrt d*Real.sqrt (T+H-q:ℕ)≤2*R →
      ENNReal.ofReal (Real.exp (-B*d)) ≤ Q (heavyBallBrownianRoute v x o σ R s C T m H) := by
  obtain ⟨L,M,Lp,hM,terminal⟩ := heavy_ball_remote_continuation
  obtain ⟨K,Kp,entrance⟩ := large_route_remote_entrance_buffer hM
  refine ⟨L+K+1,M,by positivity,hM,?_⟩
  intro h C hp cp
  filter_upwards [terminal h C hp cp,eventually_ge_atTop 4] with d term hd
  intro N T m H R s sc q k qk kS lower Q hQ v x o σ band center near hlo small upper hold
  let := hQ.gaussian.isProbabilityMeasure
  let U (f : BrownianTrajectory d) := v+σ • f (q:ℕ)
  let E := remoteEntrance v x o σ R s M T q ∩ {f | ∀ j≤T, dist (v+σ • f (j:ℕ)) x ≤ 1.25*s}
  let J := T+H-q
  let A : Set (Space d × BrownianTrajectory d) := {p |
    (∀ j≤J, dist (p.1+σ • p.2 (j:ℕ)) o ≤ 2.7003*R) ∧
    (∀ j ∈ Icc (k-q) J, dist (p.1+σ • p.2 (j:ℕ)) o ≤ 0.9*R) ∧
    ∀ j≤J, 6*s+C*((q+j:ℕ):ℝ)^(0.48:ℝ) < dist (p.1+σ • p.2 (j:ℕ)) x}
  have mA : MeasurableSet A := by
    simp only [A,ofPred_and,ofPred_forall]
    have ev (j : ℕ) : Measurable (fun p : Space d × BrownianTrajectory d => p.1+σ • p.2 j) :=
      measurable_fst.add (((measurable_trajectory_eval j).comp measurable_snd).const_smul σ)
    repeat' apply MeasurableSet.inter
    all_goals apply MeasurableSet.iInter; intro j; apply MeasurableSet.iInter; intro _
    all_goals first | exact measurableSet_le ((ev j).dist measurable_const) measurable_const
                    | exact measurableSet_lt measurable_const ((ev j).dist measurable_const)
  have sum : ((k-q:ℕ):ℝ≥0)+((T+H-k:ℕ):ℝ≥0)=J := by exact_mod_cast (show k-q+(T+H-k)=J by dsimp [J]; omega)
  have future (f : BrownianTrajectory d) (hf : f ∈ E) :
      ENNReal.ofReal (Real.exp (-L*d)/2) ≤ Q {g | (U f,g) ∈ A} := by
    have cap : Real.sqrt d*Real.sqrt (T+H-k:ℕ)≤2*R := (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le_sub_left qk.le (T+H)))) (Real.sqrt_nonneg _)).trans hold
    have test := term hQ (U f) x o sc.radius band (hf.1.2.1 q le_rfl) hlo hf.1.2.2 q J sc.cut_cap
      (k-q:ℕ) (T+H-k:ℕ) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt qk)) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt kS)) lower upper cap
    apply ((ENNReal.ofReal_le_ofReal test).trans ENNReal.ofReal_toReal_le).trans (measure_mono ?_)
    intro g hg
    exact ⟨fun j hj => hg.1 j (by rw [sum]; exact_mod_cast hj),fun j hj => hg.2.1 _
      ⟨Nat.cast_le.mpr hj.1,by rw [sum]; exact_mod_cast hj.2⟩,hg.2.2⟩
  have past : Measurable[euclideanBrownianPast (fun t (f : BrownianTrajectory d) => f t) q] U :=
    measurable_const.add ((euclideanBrownianPast_eval (V:=fun t (f : BrownianTrajectory d) => f t) (le_refl (q:ℝ≥0))).const_smul σ)
  have mE : MeasurableSet[euclideanBrownianPast (fun t (f : BrownianTrajectory d) => f t) q] E := by
    let := euclideanBrownianPast (fun t (f : BrownianTrajectory d) => f t) (q:ℝ≥0)
    apply (remoteEntrance_past v x o σ R s M sc.cutoff_lt_cut.le).inter
    simp only [ofPred_forall]
    apply MeasurableSet.iInter; intro j; apply MeasurableSet.iInter; intro hj
    have ev := euclideanBrownianPast_eval (V:=fun t (f : BrownianTrajectory d) => f t)
      (Nat.cast_le.mpr (hj.trans sc.cutoff_lt_cut.le) : (j:ℝ≥0)≤q)
    exact measurableSet_le ((measurable_const.add (ev.const_smul σ)).dist measurable_const) measurable_const
  have both := brownian_route_restart_lower hQ q past mE mA future
  have start := entrance sc hQ v x o band center near small
  have price : Real.exp (-(L+K+1)*d) ≤ (Real.exp (-L*d)/2)*Real.exp (-K*d) := by
    rw [show (Real.exp (-L*d)/2)*Real.exp (-K*d) = Real.exp (-L*d+ -K*d)/2 by rw [Real.exp_add]; ring,
      le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (mul_le_mul_of_nonneg_left (show 2≤Real.exp (d:ℝ) by
      have dr : (4:ℝ)≤d := by exact_mod_cast hd
      linarith only [dr,Real.add_one_le_exp (d:ℝ)]) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]; linarith
  apply ((ENNReal.ofReal_le_ofReal price).trans_eq (ENNReal.ofReal_mul (by positivity))).trans
  apply ((mul_le_mul_right start _).trans both).trans (measure_mono ?_)
  rintro f ⟨pref,post⟩
  have shift (j : ℕ) (le : q≤j) : v+σ • f (j:ℕ)=U f+σ • trajectoryAfter q f (j-q:ℕ) := by
    change _ = v+σ • f q+σ • (f ((q:ℝ≥0)+((j-q:ℕ):ℝ≥0))-f q)
    rw [show (q:ℝ≥0)+((j-q:ℕ):ℝ≥0)=j by exact_mod_cast Nat.add_sub_of_le le,smul_sub]; abel
  have collar (j : ℕ) (stop : j≤T+H) : dist (v+σ • f (j:ℕ)) o≤2.7003*R := by
    by_cases le : j≤q
    · linarith only [pref.1.2.1 j le,sc.radius]
    · rw [shift j (le_of_not_ge le)]
      exact post.1 (j-q) (Nat.sub_le_sub_right stop q)
  refine ⟨pref.2,fun j hj => (collar j hj).trans (by linarith only [sc.radius]),fun j hj => collar j hj.2,?_,?_⟩
  · intro j hj
    rw [shift j (qk.le.trans hj.1)]
    exact post.2.1 _ ⟨Nat.sub_le_sub_right hj.1 q,Nat.sub_le_sub_right hj.2 q⟩
  · intro j hj
    have le : q≤j := hj.1
    rw [shift j le]
    simpa only [Nat.add_sub_of_le le] using post.2.2 (j-q) (Nat.sub_le_sub_right hj.2 q)

/-- The Brownian source test has exponentially large enough mass at all monitored radii,
with the printed integer clocks and a dimension-independent route cost. -/
theorem heavy_ball_brownian_route :
    ∃ B : ℝ, 0<B ∧ ∀ h C : ℝ, 0<h → 0<C → ∀ᶠ d : ℕ in atTop,
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (v x o : Space d) {σ R s : ℝ}, σ ∈ Icc 0.1 0.4 → dist x o≤2.7*R → dist v x≤s →
      Real.exp (h*d)≤s → 1000*s≤R →
      ENNReal.ofReal (Real.exp (-B*d)) ≤ Q (heavyBallBrownianRoute v x o σ R s C
        ⌊(1/4096)*s^2/d⌋₊ ⌈40*s^2/d⌉₊ (2*⌈R^2/d⌉₊)) := by
  obtain ⟨B,M,Bp,hM,remote⟩ := heavy_ball_separated_route
  let K := 10000*(M+4)
  have kp : 1≤K := by dsimp [K]; linarith only [hM]
  obtain ⟨L,Lp,close⟩ := comparable_route_tube kp
  refine ⟨max B L,Bp.trans_le (le_max_left ..),?_⟩
  intro h C hp cp
  filter_upwards [remote h C hp cp,heavy_ball_inward_clocks hp,large_route_scales hp,heavy_ball_route_error hp cp]
    with d separated clocks scale err
  intro Q hQ v x o σ R s band center vx big ratio
  let T := ⌊(1/4096)*s^2/d⌋₊
  let m := ⌈40*s^2/d⌉₊
  let H := 2*⌈R^2/d⌉₊
  let q := m/2
  let k := (2*H+4)/5
  have sc := scale (N:=⌈100*R^2⌉₊) big ratio (Nat.le_ceil _)
  obtain ⟨qk,kS,lo,hi,hold⟩ := clocks s R big ratio
  have near : dist v x≤s+3*unitVolumeRadius d+3 := by linarith only [vx,unitVolumeRadius_pos d]
  have lower {G : ℝ} (le : G≤max B L) : ENNReal.ofReal (Real.exp (-(max B L)*d)) ≤ ENNReal.ofReal (Real.exp (-G*d)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) (Nat.cast_nonneg _)))
  by_cases far : (M+4)*s≤R/10000
  · exact (lower (le_max_left ..)).trans (separated sc qk kS lo hQ v x o band center near big far hi hold)
  have comparable : R≤K*s := by dsimp [K]; linarith only [lt_of_not_ge far]
  have tube := close sc hQ v x o band center near comparable q sc.cutoff_lt_cut (qk.trans kS)
    sc.entrance_lower (sc.entrance_upper.trans (by linarith only [sc.testRadius])) hold
  have paid := err R (big.trans (by linarith only [ratio,sc.testRadius]))
  apply (lower (le_max_right ..)).trans (tube.trans (measure_mono ?_))
  rintro f ⟨early,collar,late⟩
  refine ⟨early,?_,collar,?_,?_⟩
  · intro j hj
    by_cases front : j≤T
    · linarith only [dist_triangle (v+σ • f (j:ℕ)) x o,early j front,center,ratio,sc.radius]
    · linarith only [collar j ⟨le_of_not_ge front,hj⟩,sc.radius]
  · intro j hj
    linarith only [(late j ⟨qk.le.trans hj.1,hj.2⟩).1,sc.radius]
  · intro j hj
    have stop := (Nat.cast_le.mpr hj.2 : (j:ℝ)≤(T+H:ℕ)).trans sc.horizon_size
    have budget := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) stop
      (by norm_num : (0:ℝ)≤0.48)) cp.le).trans paid
    linarith only [(late j hj).2,budget,ratio,sc.radius]

end Capacity.Paper62
