import Paper62.ChildTrialComparisonScales
import Paper62.LemmaFiveTwo
import Paper62.PropositionFiveOne
import Paper62.EntranceTerminalStep
import Paper62.EntranceComparisonLaw

/-! Join the actual fresh walk to a Brownian suffix independent of the
burn-in prefix. Only the Brownian path needs the prefix independence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal
namespace Capacity.Paper62

theorem trial_log_error_price {c C η : ℝ} (cp : 0<c) (_Cp : 0<C) (ep : 0<η) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℝ, (d:ℝ)≤s → C*Real.exp (-c*s^2)≤η := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C/(η*c)),eventually_ge_atTop 1] with d bound hd
  intro s h
  have d1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have s1 := d1.trans h
  have enough := (div_le_iff₀ (mul_pos ep cp)).mp (bound.trans (h.trans (le_self_pow₀ s1 (by decide : 2≠0))))
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  nlinarith only [enough,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*s^2)) ep.le,ep]

theorem child_trial_walk_coupling.{u} :
    ∃ C h₀ : ℝ, 0<C ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ α A a h η : ℝ,
      0<α → 20*α<h₁ → 0≤A → 0≤a → 0<h → 6*h<Real.log 1.02 → 0<η →
      ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let b := ⌊(r:ℝ)^(0.1:ℝ)⌋₊
      let H := 2*⌈(R:ℝ)^2/(d:ℝ)^2⌉₊
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j∈Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) T A (Real.exp (h*d)) ε δ →
      ∃ σ∈Icc (0.1:ℝ) 0.4, ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
        StandardBrownianMotion (fun t z => z.2 t) M ∧ ∀ w : Space d,
        let W := fun (z : (ℕ → Ω) × BrownianTrajectory d) (j : ℕ) => w+intervalEndpoint cfg 0 j z.1
        HasLaw W (poissonGreedyLaw μ cfg w) M ∧ IndepFun (fun z => freezePath b (W z)) Prod.snd M ∧
        M {z | ∃ j∈Finset.Icc b H, C*(j:ℝ)^(0.48:ℝ)<dist (W z j) (W z b+σ • z.2 (j-b:ℕ))}≤ENNReal.ofReal η := by
  obtain ⟨c,K,hB,cp,Kp,hBp,test⟩ := lemma_five_two.{u}
  obtain ⟨hJ,hJp,join⟩ := proposition_five_one.{u}
  refine ⟨K+2,min hB hJ,by linarith only [Kp],lt_min hBp hJp,?_⟩
  intro h₁ h1 low α A a h η pos sep hA ap hpos gap ep
  filter_upwards [test h₁ h1 (low.trans (min_le_left ..)) α A a h 6 pos sep hA ap hpos gap,
    join h₁ h1 (low.trans (min_le_right ..)) α A a h 6 pos sep hA ap hpos gap (by norm_num),
    child_trial_comparison_scales pos ap Kp,trial_log_error_price cp Kp (half_pos ep),
    trial_log_error_price (by norm_num : 0<(1/20:ℝ)) (by norm_num : (0:ℝ)<1000) (half_pos ep),eventually_ge_atTop 25]
    with d test join scales brownPrice joinPrice hd
  intro T beyond R ε δ r b H Ω _ μ _ cfg poisson hc prior windows
  obtain ⟨b2,_,bh,time,logb,db,_⟩ := scales T beyond
  change 2≤b at b2
  change b≤H/2 at bh
  change 2*H<T at time
  change (d:ℝ)^(-6:ℝ)*Real.exp (α*d)≤Real.log b at logb
  change (d:ℝ)≤Real.log b at db
  have delay : b≤H := by omega
  have ef : 1/(1000*((d:ℝ)+a+1))=ε := by dsimp only [ε]; field_simp; ring
  have win : earlierCoreWindows μ cfg (baseHorizon α d) T A (Real.exp (h*d)) (1/(1000*((d:ℝ)+a+1)))
      ((1/(1000*((d:ℝ)+a+1)))/(10*(d+1))) := by simpa only [ef] using windows
  obtain ⟨σ,diff,coupling⟩ := test T H beyond time poisson hc prior win
  obtain ⟨M,prob,stream,br,ind,error⟩ := coupling b
  let := prob
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have err := error b b2 delay logb
  have js := (join T beyond poisson hc prior win).2.1 0 b (by omega : b≤T) logb
  simp only [ef] at js
  let F := {x | ∃ j≤T-b, 2*((b+j:ℕ):ℝ)^(3*ε)<‖intervalJoin cfg 0 b j x‖}
  have mF : MeasurableSet F := by
    simp only [F,ofPred_exists,ofPred_and]
    refine MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (measurableSet_lt measurable_const ?_)
    exact (((((measurable_pi_apply (b+j)).comp (measurable_intervalPath hc 0)).sub ((measurable_pi_apply b).comp (measurable_intervalPath hc 0))).sub
      ((measurable_pi_apply j).comp (measurable_intervalPath hc (0+b)))).norm)
  have jc : M (Prod.fst ⁻¹' F)≤ENNReal.ofReal (η/2) := by
    apply (stream.measure_eq mF).le.trans (js.trans ?_)
    rw [← ENNReal.ofReal_ofNat (n:=1000),← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by convert joinPrice _ db using 2 <;> ring)
  have bc := err.trans (ENNReal.ofReal_le_ofReal (brownPrice _ db))
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have ex : 3*ε≤0.48 := by
    rw [← ef,mul_div_assoc',mul_one]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [dr,ap]
  refine ⟨σ,diff,M,prob,br,?_⟩
  intro w W
  refine ⟨(entrance_walk_law poisson hc (by omega) w).comp stream,frozen_walk_prefix_indep (L:=Prod.fst) hc w ind,?_⟩
  apply (measure_mono (t:=Prod.fst ⁻¹' F ∪ {z : (ℕ → Ω) × BrownianTrajectory d | ∃ j≤H, K*((max b j:ℕ):ℝ)^(0.48:ℝ)<‖intervalEndpoint cfg b j z.1-σ • z.2 j‖}) ?_).trans
    ((measure_union_le ..).trans ((add_le_add jc bc).trans_eq (by rw [← ENNReal.ofReal_add (half_pos ep).le (half_pos ep).le,add_halves])))
  rintro z ⟨j,hj,far⟩
  obtain ⟨bj,jH⟩ := Finset.mem_Icc.mp hj
  by_contra bad
  let i := j-b
  have ij : b+i=j := by dsimp only [i]; omega
  have ib : i≤T-b := by dsimp only [i]; omega
  have iH : i≤H := by dsimp only [i]; omega
  have mx : max b i≤j := max_le bj (Nat.sub_le ..)
  have first : ‖intervalJoin cfg 0 b i z.1‖≤2*((b+i:ℕ):ℝ)^(3*ε) := le_of_not_gt (fun h => bad (Or.inl ⟨i,ib,h⟩))
  have second : ‖intervalEndpoint cfg b i z.1-σ • z.2 i‖≤K*((max b i:ℕ):ℝ)^(0.48:ℝ) := le_of_not_gt (fun h => bad (Or.inr ⟨i,iH,h⟩))
  have op := norm_add_le (intervalJoin cfg 0 b i z.1) (intervalEndpoint cfg b i z.1-σ • z.2 i)
  have eq : W z j-(W z b+σ • z.2 i)=intervalJoin cfg 0 b i z.1+(intervalEndpoint cfg b i z.1-σ • z.2 i) := by
    dsimp only [W,intervalJoin,zero_add]; rw [ij]; abel
  rw [dist_eq_norm,eq] at far
  rw [ij] at first
  have j1 : 1≤(j:ℝ) := by exact_mod_cast (show 1≤j by omega)
  have one := Real.rpow_le_rpow_of_exponent_le j1 ex
  have two := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr mx) (by norm_num : (0:ℝ)≤0.48)) Kp.le
  linarith only [op,first,second,one,two,far]

end Capacity.Paper62

