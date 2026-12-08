import Paper62.HeavyBallCoupledSource
import Paper62.HeavyBallSourceWidths
import Paper62.HeavyBallMovingHistory
import Paper62.HeavyBallEarlyJumps
import Paper62.HeavyBallCutoffScale
import Paper62.LemmaFiveTwo
import Paper62.LargeRouteErrors
import Paper62.EntranceComparisonLaw

/-! Positive mass for the original source walk at a monitored ball in Proposition 6.3. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

private theorem source_comparison_cost {c C : ℝ} (cp : 0<c) (Cp : 0<C) (B : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ x : ℝ, Real.exp (d:ℝ)≤x →
      C*Real.exp (-c*(Real.log x)^2) ≤ Real.exp (-B*d) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|Real.log C|+|B|+1)/c),eventually_ge_atTop 1]
    with d large hd
  intro x high
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have d1 : (1:ℝ)≤d := by exact_mod_cast hd
  have xp := (Real.exp_pos _).trans_le high
  have loglo := (Real.le_log_iff_exp_le xp).mpr high
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul Cp.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
  nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ cp).mp large) dp.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le loglo 2) cp.le,
    le_abs_self (Real.log C),mul_le_mul_of_nonneg_right d1 (abs_nonneg (Real.log C)),
    mul_le_mul_of_nonneg_right (le_abs_self B) dp.le,dp]

/-- At every eligible monitored ball, the fresh source path has the required buffered
route with probability at least exp(-G d). The frozen history enters only via the
unit-ball cover supplied by the common stop. All comparison and jump exceptions are
charged on the original marginals. -/
theorem heavy_ball_source_route.{u} :
    ∃ G h₀ : ℝ, 0<G ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ α A B h J : ℝ,
      0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 → 0<J →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d<n →
      let R := ⌊Real.sqrt n/10⌋₊
      let γ := 1/(10*((d:ℝ)+B+1))
      let ε := 1/(1000*((d:ℝ)+B+1))
      let δ := ε/(10*((d:ℝ)+1))
      ∀ s : ℝ, (⌈(R:ℝ)^δ⌉₊:ℝ)≤s → 1000*s≤R →
      let ℓ := s^γ
      let e := fun i : ℕ => ℓ/2+J*(s^2+i)^(3*ε)
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε δ →
      ∀ (o x v : Space d) (F : Set (Space d)), dist x o≤2.7*R → dist v x≤s →
      (∀ u : ℝ, 1≤u → ∃ K : Finset (Space d), (F ∩ ball o (2.7006*R)) ∩ ball v u ⊆ ⋃ z ∈ K, ball z 1 ∧
        (K.card:ℝ)≤(5000000*Real.sqrt d)^(8*d)*(max s (u+2))^6) →
      ENNReal.ofReal (Real.exp (-G*d)) ≤ poissonGreedyLaw μ cfg v
        (heavyBallSourceRoute (ball o (4*(R:ℝ))) (ball o (R:ℝ)) (ball x (3*s)) F x s ℓ e
          ⌊(1/4096)*s^2/d⌋₊ ⌈40*s^2/d⌉₊ (2*⌈(R:ℝ)^2/d⌉₊)) := by
  obtain ⟨B₀,Bp,route⟩ := heavy_ball_brownian_route
  obtain ⟨c,C,hb,cp,Cp,bp,compare⟩ := lemma_five_two.{u}
  obtain ⟨hj,jp,jumps⟩ := heavy_ball_early_jumps.{u}
  refine ⟨B₀+1,min hb hj,by positivity,lt_min bp jp,?_⟩
  intro h₁ h1 small α A B h J ap sep hA hB hp gap Jp
  let D := max C (2*J)
  have Dp : 0<D := Cp.trans_le (le_max_left ..)
  have Wp : 0<10+2*J := by linarith only [Jp]
  filter_upwards [route 1 (2*D) (by norm_num) (by positivity),large_route_scales (by norm_num : (0:ℝ)<1),
    heavy_ball_source_widths ap Jp Cp 5,heavy_ball_buffer_log_scale ap hB,induction_log_scales ap,
    entrance_log_scale ap 5 100,compare h₁ h1 (small.trans (min_le_left ..)) α A B h 5 ap sep hA hB hp gap,
    jumps h₁ h1 (small.trans (min_le_right ..)) α A B h 5 ap sep hA hB,
    heavy_ball_moving_history ap Wp 5 (B₀+1),source_comparison_cost cp Cp (B₀+1),
    source_comparison_cost (by norm_num : (0:ℝ)<1/20) (by norm_num : (0:ℝ)<2) (B₀+1),
    large_route_errors (by norm_num : (0:ℝ)<1) (show 0<B₀+1 by positivity),eventually_ge_atTop 10]
    with d brown scales widths lscale scale grow comparisons shorts moving price jprice more hd
  intro n beyond R γ ε δ s band ratio ℓ e Ω _ μ _ cfg poisson hc prior windows o x v F center vx packed
  have dr : (10:ℝ)≤d := by exact_mod_cast hd
  have dp : (0:ℝ)<d := by linarith only [dr]
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have den : 0<(d:ℝ)+B+1 := by linarith only [dp,hB]
  have gp : 0<γ := by dsimp only [γ]; positivity
  have g1 : γ≤1/5 := by dsimp only [γ]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [dr,hB]
  have ep : 0<ε := by dsimp only [ε]; positivity
  have ge : γ/100=ε := by dsimp only [γ,ε]; field_simp; ring
  have de : γ/(100*(10*((d:ℝ)+1)))=δ := by dsimp only [δ]; rw [← ge]; field_simp
  have xg : 2*(3*ε)≤γ/2 := by rw [← ge]; linarith only [gp]
  have smallξ : 3*ε≤1/10 := by rw [← ge]; linarith only [g1]
  have r1 : (1:ℝ)≤R := by
    have hR := (scale n beyond).1
    change Real.exp (α*d)/3 ≤ Real.log R at hR
    have rpos : 0<R := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,Real.log_zero] at hR; linarith [Real.exp_pos (α*d)]
    exact_mod_cast rpos
  have s1 : 1≤s := (Real.one_le_rpow r1 (by dsimp only [δ]; positivity)).trans ((Nat.le_ceil _).trans band)
  have sp := zero_lt_one.trans_le s1
  have range : (d:ℝ)^(-(5:ℝ))*Real.exp (α*d) ≤ Real.log ℓ := lscale n beyond s (by rwa [de])
  have long := grow.trans range
  have lp : 0<ℓ := Real.rpow_pos_of_pos sp _
  let T := ⌊(1/4096)*s^2/d⌋₊
  let m := ⌈40*s^2/d⌉₊
  let H := 2*⌈(R:ℝ)^2/d⌉₊
  let w (i : ℕ) := (10+2*J)*(ℓ+(i:ℝ)^(3*ε))
  obtain ⟨sT,ls,_,aerr,berr,step,collar,history,exitW⟩ := widths s1 ratio gp.le g1 (by positivity) xg range
  have logs := Real.log_le_log lp ls
  have hlogs := range.trans logs
  have sBig : Real.exp (d:ℝ)≤s := (Real.le_log_iff_exp_le sp).mp
    ((le_self_pow₀ d1 (by decide : 100≠0)).trans (long.trans logs))
  have sB : Real.exp (1*(d:ℝ))≤s := by simpa only [one_mul] using sBig
  have sc := scales (N:=⌈100*(R:ℝ)^2⌉₊) sB ratio (Nat.le_ceil _)
  have cap : 2*(T+H)<n := by
    have rlow : (R:ℝ)≤Real.sqrt n/10 := Nat.floor_le (by positivity)
    have rsize := pow_le_pow_left₀ (Nat.cast_nonneg R) rlow 2
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at rsize
    exact_mod_cast (show (2:ℝ)*((T+H:ℕ):ℝ)<n by nlinarith only [rsize,sc.horizon_size,one_le_pow₀ r1 (n:=2)])
  have test := comparisons n (T+H) beyond cap poisson hc prior windows
  obtain ⟨σ,diff,joint⟩ := test
  obtain ⟨M,prob,first,br,_,errors⟩ := joint 0
  let := prob
  let V := fun (p : (ℕ → Ω) × BrownianTrajectory d) => p.2
  let W := fun (p : (ℕ → Ω) × BrownianTrajectory d) (i : ℕ) => v+intervalEndpoint cfg 0 i p.1
  have law : HasLaw W (poissonGreedyLaw μ cfg v) M := (entrance_walk_law poisson hc (by omega) v).comp first
  have hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) (M.map Prod.snd) := standardBrownian_trajectory_law br (fun p => p.2.continuous)
  have ag := brown hQ v x o diff center vx sB ratio
  rw [Measure.map_apply measurable_snd (measurableSet_heavyBallBrownianRoute ..)] at ag
  have good := ENNReal.toReal_mono (measure_ne_top M _) ag
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at good
  have budget := Real.exp_pos (-(B₀+1)*d)
  have logT := hlogs.trans (Real.log_le_log sp sT)
  have Tpos : 2≤T := by
    have p := Real.add_one_le_exp (d:ℝ)
    exact_mod_cast (show (2:ℝ)≤T by linarith only [dr,p,sBig,sT])
  have cmp := errors T Tpos (Nat.le_add_right T H) logT
  have bad : M.real {z | ∃ j≤T+H, D*((max T j:ℕ):ℝ)^(0.48:ℝ)<dist (W z j) (v+σ • V z (j:ℕ))} ≤
      Real.exp (-(B₀+1)*d) := by
    apply ENNReal.toReal_le_of_le_ofReal budget.le
    apply (measure_mono ?_).trans (cmp.trans (ENNReal.ofReal_le_ofReal (price T (sBig.trans sT))))
    rintro z ⟨j,hj,fail⟩
    change _ < dist (v+intervalEndpoint cfg 0 j z.1) (v+σ • z.2 (j:ℕ)) at fail
    rw [dist_add_left,dist_eq_norm] at fail
    exact ⟨j,hj,(mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans_lt fail⟩
  have steps := (route_increment_tail sc.dimension br (fun p => p.2.continuous) diff sc.step_radius (T+H)).trans
    (ENNReal.ofReal_le_ofReal (more sc.cutoff_large (sB.trans (by linarith only [ratio,sp])) sc.horizon_size).2.2)
  have coverHit := moving sp hlogs gp.le g1 (by positivity) smallξ (T+H) poisson v (F ∩ ball o (2.7006*R)) packed (by
    intro j hj'
    have before := (Finset.mem_Ioc.mp hj').1
    have after := (Finset.mem_Ioc.mp hj').2
    have low : d^100≤T := by exact_mod_cast long.trans ((by linarith only [Real.log_le_sub_one_of_pos lp] : Real.log ℓ≤ℓ).trans (ls.trans sT))
    exact prior j (Finset.mem_Ioc.mpr ⟨by omega,by omega⟩))
  have mHit : MeasurableSet {Y : Path d | ∃ i ∈ Finset.Ioc T (T+H), Y i ∈ cthickening (w i) (F ∩ ball o (2.7006*R))} := by
    simp only [ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply i))
  have hit := (law.measure_eq mHit).le.trans coverHit
  have jump := shorts n s s1 range (show T+1≤n by omega) poisson hc (by rwa [ge]) v
  have mJump : MeasurableSet {Y : Path d | ∃ i≤T, ℓ/100<dist (Y i) (Y (i+1))} := by
    simp only [ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply (i+1))))
  have jumper := (law.measure_eq mJump).le.trans jump
  have paid : 2*ENNReal.ofReal (Real.exp (-(Real.log s)^2/20)) ≤ ENNReal.ofReal (Real.exp (-(B₀+1)*d)) := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [show -(Real.log s)^2/20 = -(1/20:ℝ)*(Real.log s)^2 by ring] using jprice s sBig
  have combined := heavy_ball_source_on_coupling sc Dp lp.le o x v F e w (fun i => by dsimp only [e]; positivity)
    M W V good bad (ENNReal.toReal_le_of_le_ofReal budget.le steps) (ENNReal.toReal_le_of_le_ofReal budget.le (jumper.trans paid))
    (ENNReal.toReal_le_of_le_ofReal budget.le hit) aerr berr step collar (fun i _ => history i) (fun i _ => exitW i)
  have mSource := measurableSet_heavyBallSourceRoute (ball o (4*(R:ℝ))) (ball o (R:ℝ)) (ball x (3*s)) F x s ℓ e T m H
  have source := combined.trans_eq (law.measureReal_eq mSource)
  apply (ENNReal.ofReal_le_ofReal (le_trans ?_ source)).trans ENNReal.ofReal_toReal_le
  have id : Real.exp (-B₀*d)=Real.exp (-(B₀+1)*d)*Real.exp d := by rw [← Real.exp_add]; congr 1; ring
  rw [id]
  nlinarith only [mul_le_mul_of_nonneg_left (show 5≤Real.exp (d:ℝ) by linarith only [Real.add_one_le_exp (d:ℝ),dr]) budget.le]

end Capacity.Paper62
