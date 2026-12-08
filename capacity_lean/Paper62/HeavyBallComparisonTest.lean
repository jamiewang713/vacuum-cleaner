import Paper62.PropositionFiveOne
import Paper62.SharedSuffixWalks
import Paper62.HeavyBallRetainedMass
import Paper62.HeavyBallCutoffScale

/-! The two-prefix test of Proposition 6.1 at the clocks in Proposition 6.3. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal
namespace Capacity.Paper62

/-- For each cut and retained cube, the walks have a joint law with both prefix
independences and the required moving error. Its exceptional probability is
bounded uniformly over the cells and cuts before charging their multiplicity. -/
theorem heavy_ball_comparison_test.{u} :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ α A B h : ℝ,
      0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d<n →
      let R := ⌊Real.sqrt n/10⌋₊
      let γ := 1/(10*((d:ℝ)+B+1))
      let ε := 1/(1000*((d:ℝ)+B+1))
      let δ := ε/(10*((d:ℝ)+1))
      ∀ s : ℝ, (⌈(R:ℝ)^δ⌉₊:ℝ)≤s → 1000*s≤R →
      let ℓ := s^γ
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε δ →
      ∀ (o x v z : Space d) (F : Set (Space d)),
      let T := ⌊(1/4096)*s^2/d⌋₊
      let H := 2*⌈(R:ℝ)^2/d⌉₊
      let q := ⌊ℓ^(1/4:ℝ)⌋₊
      ∀ t ∈ Finset.Icc q T, ∀ k ∈ retainedCubeIndices x s ℓ F,
        let y := bufferedCubeCenter ℓ k
        let a := infDist y F
        let b := ⌈a^2⌉₊
        let I := bufferedSeedEntrance (ball o (4*(R:ℝ))) y a b
        ∃ Q : Measure (Path d × Path d), HasLaw Prod.fst (poissonGreedyLaw μ cfg v) Q ∧
          HasLaw Prod.snd (poissonGreedyLaw μ cfg z) Q ∧
          IndepFun (fun w => freezePath t w.1) Prod.snd Q ∧ IndepFun Prod.fst (fun w => freezePath b w.2) Q ∧
          Q {w | w.1 t ∈ bufferedCube ℓ k ∧ w.2 ∈ I ∧ ∃ j≤H-b,
            ℓ/2+4*(s^2+j)^(3*ε)<dist (w.1 (t+j)) (w.2 (b+j))} ≤
              2000*ENNReal.ofReal (Real.exp (-(Real.log ℓ)^2/500)) := by
  obtain ⟨h₀,hp,all⟩ := proposition_five_one.{u}
  refine ⟨h₀,hp,?_⟩
  intro h₁ h1 small α A B h pos sep hA hB hpos gap
  filter_upwards [all h₁ h1 small α A B h 6 pos sep hA hB hpos gap (by norm_num),
    heavy_ball_buffer_log_scale pos hB,entrance_log_scale pos 6 3,induction_log_scales pos,eventually_ge_atTop 8192]
    with d joins cutoff grow scales hd
  intro n beyond R γ ε δ s band ratio ℓ Ω _ μ _ cfg poisson hc prior windows o x v z F T H q t ht k hk y a b I
  have dr : (8192:ℝ)≤d := by exact_mod_cast hd
  have dp : (0:ℝ)<d := by linarith only [dr]
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have gp : 0<γ := by dsimp only [γ]; positivity
  have g1 : γ≤1/5 := by dsimp only [γ]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [dr,hB]
  have ep : 0<ε := by dsimp only [ε]; positivity
  have ge : γ/100=ε := by dsimp only [γ,ε]; field_simp; ring
  have de : γ/(100*(10*((d:ℝ)+1)))=δ := by dsimp only [δ]; rw [← ge]; field_simp
  have r1 : (1:ℝ)≤R := by
    have hR := (scales n beyond).1
    change Real.exp (α*d)/3≤Real.log R at hR
    have rp : 0<R := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,Real.log_zero] at hR; linarith [Real.exp_pos (α*d)]
    exact_mod_cast rp
  have s1 : 1≤s := (Real.one_le_rpow r1 (by dsimp only [δ]; positivity)).trans ((Nat.le_ceil _).trans band)
  have sp := zero_lt_one.trans_le s1
  have lp : 0<ℓ := Real.rpow_pos_of_pos sp _
  have ls : ℓ≤s := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s1 (show γ≤1 by linarith only [g1])
  have bandlog := cutoff n beyond s (by rwa [de])
  let L := (d:ℝ)^(-(6:ℝ))*Real.exp (α*d)
  have shift : (d:ℝ)^(-(5:ℝ))*Real.exp (α*d)=L*d := by
    dsimp only [L]; rw [show -(5:ℝ) = -6+1 by norm_num,Real.rpow_add dp,Real.rpow_one]; ring
  rw [shift] at bandlog
  have L1 : 1≤L := (one_le_pow₀ d1 (n:=3)).trans grow
  have long : (d:ℝ)^3≤ℓ := grow.trans
    ((by nlinarith only [bandlog,mul_le_mul_of_nonneg_left d1 (zero_le_one.trans L1)] : L≤Real.log ℓ).trans
      (by linarith only [Real.log_le_sub_one_of_pos lp]))
  have dim : 8192*(d:ℝ)≤s := by
    nlinarith only [long,ls,mul_le_mul_of_nonneg_right dr dp.le,
      mul_le_mul_of_nonneg_right dr (sq_nonneg (d:ℝ))]
  have l4 : 4≤ℓ := by nlinarith only [long,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8192) dr 3]
  have square : ℓ^2≤s := by
    dsimp only [ℓ]; rw [← Real.rpow_mul_natCast sp.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s1 (show γ*(2:ℕ)≤1 by push_cast; linarith only [g1])
  have ra := ((mem_retainedCubeIndices (by omega) x s lp F k).mp hk).2
  change 0.9*ℓ≤a ∧ a≤1.1*ℓ at ra
  have ap : 0<a := by linarith only [ra.1,lp]
  obtain ⟨q1,_,clock⟩ := heavy_ball_retained_clocks (d:=d) (by omega) dim ratio l4 square
  have qb : q≤b := (clock a ra.1 ra.2).1
  have qt := (Finset.mem_Icc.mp ht).1
  have dimlog : 20≤Real.log ℓ := by nlinarith only [bandlog,L1,mul_le_mul_of_nonneg_right dr (zero_le_one.trans L1)]
  have qpos : (0:ℝ)<q := Nat.cast_pos.mpr q1
  have qsize := Nat.lt_floor_add_one (ℓ^(1/4:ℝ))
  have qR : (1:ℝ)≤q := by exact_mod_cast q1
  have qlog := Real.log_le_log (Real.rpow_pos_of_pos lp (1/4:ℝ)) (show ℓ^(1/4:ℝ)≤2*q by linarith only [qsize,qR])
  rw [Real.log_rpow lp,Real.log_mul (by norm_num) qpos.ne'] at qlog
  have logq : Real.log ℓ/5≤Real.log q := by linarith only [qlog,dimlog,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have Lq : L≤Real.log q := by nlinarith only [bandlog,logq,mul_le_mul_of_nonneg_right dr (zero_le_one.trans L1),L1]
  have ts : (t:ℝ)≤s^2 := by
    have h := (le_div_iff₀ dp).mp ((Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2 : (t:ℝ)≤T).trans (Nat.floor_le (by positivity)))
    nlinarith only [h,mul_le_mul_of_nonneg_left d1 (Nat.cast_nonneg (α:=ℝ) t),sq_nonneg s]
  have bs : (b:ℝ)≤s^2 := by
    nlinarith only [Nat.ceil_lt_add_one (sq_nonneg a),pow_le_pow_left₀ ap.le ra.2 2,
      square,mul_le_mul_of_nonneg_right (show 3≤s by linarith only [dim,dr]) sp.le,dim,dr]
  have clockCap (c : ℕ) (cs : (c:ℝ)≤s^2) : c+H≤n := by
    have sub : s≤(R:ℝ) := by linarith only [ratio,sp]
    have Rlo : (R:ℝ)≤Real.sqrt n/10 := Nat.floor_le (by positivity)
    have Rs := pow_le_pow_left₀ (Nat.cast_nonneg R) Rlo 2
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at Rs
    have high := (lt_div_iff₀ dp).mp (show ((⌈(R:ℝ)^2/d⌉₊:ℕ):ℝ)-1<(R:ℝ)^2/d by linarith only [Nat.ceil_lt_add_one (by positivity : 0≤(R:ℝ)^2/d)])
    have hceil : (⌈(R:ℝ)^2/d⌉₊:ℝ)≤(R:ℝ)^2+1 := by
      have one : (1:ℝ)≤⌈(R:ℝ)^2/d⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (show 0<(R:ℝ)^2/d by positivity)
      nlinarith only [high,mul_le_mul_of_nonneg_right d1 (sub_nonneg.mpr one)]
    apply (Nat.cast_le (α:=ℝ)).mp
    simp only [H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hceil,Rs,cs,pow_le_pow_left₀ sp.le sub 2,one_le_pow₀ r1 (n:=2)]
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  let cost := ENNReal.ofReal (Real.exp (-(Real.log ℓ)^2/500))
  let tol (c j : ℕ) := 2*((c+j:ℕ):ℝ)^(3*ε)
  have compare (c : ℕ) (qc : q≤c) (cs : (c:ℝ)≤s^2) :
      ν {w | ∃ j≤H-b, tol c j<‖intervalJoin cfg 0 c j w‖} ≤ 1000*cost := by
    have horizon := clockCap c cs
    have logc := Real.log_le_log qpos (Nat.cast_le.mpr qc)
    have localJoin := (joins n beyond poisson hc prior windows).2.1 0 c (by omega) (Lq.trans logc)
    have incl : {w | ∃ j≤H-b, tol c j<‖intervalJoin cfg 0 c j w‖} ⊆
        {w | ∃ j≤n-c, 2*((c+j:ℕ):ℝ)^(3*ε)<‖intervalJoin cfg 0 c j w‖} := by
      rintro w ⟨j,hj,hit⟩; exact ⟨j,by omega,hit⟩
    apply (measure_mono incl).trans (localJoin.trans ?_)
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith only [pow_le_pow_left₀ (by linarith only [dimlog] : 0≤Real.log ℓ/5) (logq.trans logc) 2]
  obtain ⟨Q,lw,rw',li,ri,fail⟩ := shared_suffix_walk_comparison poisson hc (by omega) v z t b (H-b) (ℓ/2) (tol t) (tol b)
  refine ⟨Q,lw,rw',li,ri,?_⟩
  apply (measure_mono ?_).trans (fail.trans ((add_le_add (compare t qt ts) (compare b qb bs)).trans_eq ?_))
  · rintro w ⟨cell,seed,j,hj,far⟩
    have tip := (bufferedCube_geometry (by omega) lp).2.2 k cell
    change dist (w.1 t) y<ℓ/100 at tip
    have other : dist (w.2 b) y<a/3 := seed.1
    refine ⟨by linarith only [dist_triangle (w.1 t) y (w.2 b),dist_comm y (w.2 b),tip,other,ra.2,lp],j,hj,?_⟩
    have upper (c : ℕ) (cs : (c:ℝ)≤s^2) : tol c j≤2*(s^2+j)^(3*ε) := by
      dsimp only [tol]; push_cast
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow (by positivity) (by linarith only [cs]) (by positivity)
    linarith only [far,upper t ts,upper b bs]
  · ring

end Capacity.Paper62
