import Paper62.TestSlabEstimates
import Paper62.SlabComparisonLaw
import Paper62.DyadicSlabPasting

/-! The one joint law of the walk and the capacity-test Brownian path on
all dyadic slabs, including the terminal slab containing S. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Capacity.Paper62

theorem capacity_test_pasted_law.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T S : ℕ, baseHorizon α d < T → 2*S ≤ T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      let N := baseHorizon α d
      (∀ j ∈ Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      let Mstar : ℕ := 2^T.log2
      let σ := Real.sqrt ((∫ Y, ‖Y Mstar‖^2 ∂poissonGreedyLaw μ cfg 0)/Mstar)/Real.sqrt d
      let E (w : (ℕ → Ω) × BrownianTrajectory d) (j : ℕ) := intervalEndpoint cfg 0 j w.1-σ • w.2 j
      σ ∈ Icc 0.1 0.4 ∧ ∃ Q : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure Q ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) Q ∧ StandardBrownianMotion (fun t w => w.2 t) Q ∧
        (∀ n : ℕ, 2 ≤ n → Real.exp d ≤ n → n ≤ N →
          Q {w | ∃ j ≤ n, 80002*(n:ℝ)^(0.46:ℝ) < ‖E w j‖} ≤ ENNReal.ofReal (323*Real.exp (-(Real.log n)^2/32000))) ∧
        ∀ l : ℕ, let m := 2^l*N
          m < S → Q {w | ∃ j ≤ m, 80004*(m:ℝ)^(0.46:ℝ) < ‖E w (m+j)-E w m‖} ≤
            ENNReal.ofReal (332*Real.exp (-(Real.log m)^2/32000)) := by
  obtain ⟨H,hH,pieces⟩ := capacity_test_slab_laws.{u}
  refine ⟨H,hH,?_⟩
  intro h₁ h₁p small α A B h hα sep hA hB hh gap
  filter_upwards [pieces h₁ h₁p small α A B h hα sep hA hB hh gap,induction_maximal_join_tail.{u} hα hA hB hh gap] with d pieces joins
  intro T S above stop Ω _ μ _ cfg hp hc ε N prior win Mstar σ E
  by_cases within : S ≤ N
  · obtain ⟨range,⟨Q,⟨hQ,walk,br⟩,baseTest⟩,_⟩ := pieces T above hp hc prior win
    refine ⟨range,Q,hQ,walk,br,baseTest,?_⟩
    intro l m ms
    exact (ms.not_ge (within.trans (Nat.le_mul_of_pos_left N (Nat.two_pow_pos l)))).elim
  have NS : N < S := Nat.lt_of_not_ge within
  have sp : 0 < S := (Nat.zero_le _).trans_lt NS
  obtain ⟨range,⟨M₀,law₀,base⟩,higher⟩ := pieces T (by omega) hp hc prior win
  obtain ⟨b,eqN⟩ := (baseHorizon_spec α d).1.1.1
  change N=2^b at eqN
  have bs : b ≤ S.log2 := (Nat.le_log2 sp.ne').mpr (eqN ▸ NS.le)
  let K := S.log2-b+1
  let cut (i : ℕ) := dyadicSlabCut i*N
  have mc : Monotone cut := fun _ _ h => Nat.mul_le_mul_right N (dyadicSlabCut_mono h)
  have cut0 : cut 0=0 := by simp [cut,dyadicSlabCut]
  have cut1 : cut 1=N := by simp [cut,dyadicSlabCut]
  have elem (l : ℕ) : cut (l+1)=2^l*N := rfl
  have enough (l : ℕ) (hl : l+1 ≤ K) : 2^l*N ≤ S := by
    have exp : l+b ≤ S.log2 := by dsimp [K] at hl; omega
    rw [eqN,← pow_add]; exact (Nat.le_log2 sp.ne').mp exp
  let Z := (ℕ → Ω) × BrownianTrajectory d
  let law (q : Measure Z) := IsProbabilityMeasure q ∧
    HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) q ∧ StandardBrownianMotion (fun t w => w.2 t) q
  have get (i : Fin (K+1)) : ∃ q : Measure Z, law q ∧
      (i.val=0 → ∀ n : ℕ, 2 ≤ n → Real.exp d ≤ n → n ≤ N →
        q {w | ∃ j ≤ n, 80002*(n:ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg (cut i) j w.1-σ • w.2 j‖} ≤
          ENNReal.ofReal (323*Real.exp (-(Real.log n)^2/32000))) ∧
      ((0 < i.val) → let m := cut i;
        q {w | ∃ j ≤ m, 80002*(m:ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg m j w.1-σ • w.2 j‖} ≤
          ENNReal.ofReal (323*Real.exp (-(Real.log m)^2/32000))) := by
    rcases Nat.eq_zero_or_pos i.val with zero | pos
    · exact ⟨M₀,law₀,fun _ => by rw [zero,cut0]; exact base,fun h => by omega⟩
    · let l := i.val-1
      have eq : l+1=i.val := by dsimp [l]; omega
      have ms := enough l (by have := i.isLt; omega)
      obtain ⟨q,hq,err⟩ := higher l (by change 2*(2^l*N) ≤ T; omega)
      refine ⟨q,hq,fun h => by omega,fun _ => ?_⟩
      simpa only [← eq,elem] using err
  choose M hM hb hl using get
  let _ (i : Fin (K+1)) : IsProbabilityMeasure (M i) := (hM i).1
  obtain ⟨Q,hQ,stream,br,all⟩ := slab_comparison_pasting hc cut mc cut0 M (fun i => (hM i).2.1) (fun i => (hM i).2.2)
  refine ⟨range,Q,hQ,stream,br,?_,?_⟩
  · intro n n₂ large nN
    let i : Fin (K+1) := 0
    have bound := all i n (by intro _; change cut 0+n ≤ cut 1; rwa [cut0,cut1,zero_add]) σ (fun _ => 80002*(n:ℝ)^(0.46:ℝ))
    have result := bound.le.trans (hb i rfl n n₂ large nN)
    change cut i = 0 at cut0
    rw [cut0] at result
    apply (measure_mono_ae ?_).trans result
    filter_upwards [br.zero_ae] with w hw
    rintro ⟨j,hj,far⟩
    refine ⟨j,hj,?_⟩
    simpa only [Nat.zero_add,Nat.cast_zero,hw,sub_zero,E] using far
  · intro l m ms
    have ms := ms.le
    have mp : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) (eqN ▸ Nat.two_pow_pos _)
    have exp : l+b ≤ S.log2 := (Nat.le_log2 sp.ne').mpr (by rw [pow_add,← eqN]; exact ms)
    let i : Fin (K+1) := ⟨l+1,by dsimp [K]; omega⟩
    have ci : cut i=m := elem l
    have next : cut i+m=cut (i.val+1) := by rw [ci]; change m+m=2^(l+1)*N; dsimp only [m]; ring
    let R := 80002*(m:ℝ)^(0.46:ℝ)
    have part := hl i (show 0 < i.val from Nat.zero_lt_succ l)
    dsimp only at part
    rw [ci] at part
    have pass := all i m (fun _ => next.le) σ (fun _ => R)
    rw [ci] at pass
    have inc := pass.le.trans part
    let J := {w | ∃ j ≤ m, ((m+m:ℕ):ℝ)^(2*ε) < ‖intervalJoin cfg 0 m j w‖}
    have earlier (j : ℕ) (hj : j ∈ Finset.Ioc (d^100) (min m (m+m-1))) :=
      prior j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,by have := (Finset.mem_Ioc.mp hj).2; omega⟩)
    have nm : N ≤ m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have big : N < m+m := by omega
    have tail := joins 0 m m big hp hc earlier (win (m+m) big (by omega))
    have join : Q (Prod.fst ⁻¹' J) ≤ 9*ENNReal.ofReal (Real.exp (-(Real.log (m+m:ℕ))^2/20)) :=
      (Measure.le_map_apply stream.aemeasurable _).trans (by rw [stream.map_eq]; exact tail)
    have ma : 2*ε ≤ 0.46 := by
      dsimp [ε]; rw [mul_one_div]; apply (div_le_iff₀ (by positivity)).mpr
      linarith [Nat.cast_nonneg (α:=ℝ) d]
    have bound : ((m+m:ℕ):ℝ)^(2*ε) ≤ 2*(m:ℝ)^(0.46:ℝ) := by
      apply (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤m+m)) ma).trans
      rw [Nat.cast_add,← two_mul,Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (0.46:ℝ)≤1)
    apply (measure_mono ?_).trans ((measure_union_le ..).trans ((add_le_add join inc).trans ?_))
    · rintro w ⟨j,hj,bad⟩
      by_cases high : ((m+m:ℕ):ℝ)^(2*ε) < ‖intervalJoin cfg 0 m j w.1‖
      · exact Or.inl ⟨j,hj,high⟩
      · refine Or.inr ⟨j,hj,?_⟩
        have eq : E w (m+j)-E w m = intervalJoin cfg 0 m j w.1+
            (intervalEndpoint cfg m j w.1-σ • (w.2 (m+j:ℕ)-w.2 m)) := by
          simp only [E,intervalJoin,zero_add,smul_sub]; abel
        rw [eq] at bad
        dsimp only [R]
        linarith only [bad,norm_add_le (intervalJoin cfg 0 m j w.1) (intervalEndpoint cfg m j w.1-σ • (w.2 (m+j:ℕ)-w.2 m)),le_of_not_gt high,bound]
    · have lo := Real.log_nonneg (by exact_mod_cast mp : (1:ℝ) ≤ m)
      have logs := Real.log_le_log (Nat.cast_pos.mpr mp) (Nat.cast_le.mpr (Nat.le_add_right m m))
      have cost := Real.exp_le_exp.mpr (show -(Real.log (m+m:ℕ))^2/20 ≤ -(Real.log m)^2/32000 by
        linarith only [pow_le_pow_left₀ lo logs 2,sq_nonneg (Real.log m)])
      rw [← ENNReal.ofReal_ofNat (n:=9),← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal; linarith only [cost]

end Capacity.Paper62
