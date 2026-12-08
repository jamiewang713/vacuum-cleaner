import Paper62.TestCoefficientReplacement
import Paper62.FixedHorizonComparison
import Paper62.FreshSuffixTest

/-! The base and successive slabs of Lemma 5.2 at one deterministic coefficient. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace Capacity.Paper62

private theorem combine_comparisons {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (P : Measure Z) (X Y W : Z → ℕ → E) (n : ℕ) (r s : ℝ) :
    P {w | ∃ j ≤ n, r+s < ‖X w j-W w j‖} ≤
      P {w | ∃ j ≤ n, r < ‖X w j-Y w j‖}+P {w | ∃ j ≤ n, s < ‖Y w j-W w j‖} := by
  apply (measure_mono ?_).trans (measure_union_le ..)
  rintro w ⟨j,hj,bad⟩
  by_cases large : r < ‖X w j-Y w j‖
  · exact Or.inl ⟨j,hj,large⟩
  · exact Or.inr ⟨j,hj,by linarith only [bad,norm_sub_le_norm_sub_add_norm_sub (X w j) (Y w j) (W w j),le_of_not_gt large]⟩

private theorem common_slab_failure {n m : ℕ} (np : 0 < n) (nm : n ≤ m) :
    ENNReal.ofReal (322*Real.exp (-(Real.log m)^2/32000))+ENNReal.ofReal (Real.exp (-(Real.log (2*n))^2)) ≤
      ENNReal.ofReal (323*Real.exp (-(Real.log n)^2/32000)) := by
  have lo := Real.log_nonneg (by exact_mod_cast np : (1:ℝ) ≤ n)
  have hi := Real.log_le_log (Nat.cast_pos.mpr np) (Nat.cast_le.mpr nm)
  have hi₂ : Real.log n ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (Nat.cast_pos.mpr np) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have e₁ := Real.exp_le_exp.mpr (show -(Real.log m)^2/32000 ≤ -(Real.log n)^2/32000 by linarith only [pow_le_pow_left₀ lo hi 2])
  have e₂ := Real.exp_le_exp.mpr (show -(Real.log (2*n))^2 ≤ -(Real.log n)^2/32000 by linarith only [pow_le_pow_left₀ lo hi₂ 2,sq_nonneg (Real.log n)])
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; linarith only [e₁,e₂]

theorem capacity_test_slab_laws.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d < T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      let N := baseHorizon α d
      (∀ j ∈ Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      let β (j : ℕ) := Real.sqrt ((∫ Y, ‖Y j‖^2 ∂poissonGreedyLaw μ cfg 0)/j)
      let σ := β (2^T.log2)/Real.sqrt d
      let law (M : Measure ((ℕ → Ω) × BrownianTrajectory d)) := IsProbabilityMeasure M ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧ StandardBrownianMotion (fun t w => w.2 t) M
      σ ∈ Icc 0.1 0.4 ∧
      (∃ M, law M ∧ ∀ n : ℕ, 2 ≤ n → Real.exp d ≤ n → n ≤ N →
        M {w | ∃ j ≤ n, 80002*(n:ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg 0 j w.1-σ • w.2 j‖} ≤
        ENNReal.ofReal (323*Real.exp (-(Real.log n)^2/32000))) ∧
      ∀ l : ℕ, let m := 2^l*N
        2*m ≤ T → ∃ M, law M ∧
        M {w | ∃ j ≤ m, 80002*(m:ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg m j w.1-σ • w.2 j‖} ≤
        ENNReal.ofReal (323*Real.exp (-(Real.log m)^2/32000)) := by
  obtain ⟨H,hH,grid⟩ := induction_fixed_horizon_comparison.{u}
  obtain ⟨G,hG,base⟩ := route_coupling_through_base.{u}
  obtain ⟨J,hJ,variation⟩ := induction_local_dyadic_coefficient.{u}
  obtain ⟨c,F,_,hF,variance⟩ := induction_variance_estimates.{u}
  refine ⟨min (min H G) (min J F),lt_min (lt_min hH hG) (lt_min hJ hF),?_⟩
  intro h₁ h₁p small α A B h hα sep hA hB hh gap
  have left := small.trans (min_le_left (min H G) (min J F))
  have right := small.trans (min_le_right (min H G) (min J F))
  filter_upwards [grid h₁ h₁p (left.trans (min_le_left ..)) α A B h hα sep hA hB hh gap,
    base h₁ h₁p (left.trans (min_le_right ..)) α hα sep 1 (by norm_num),
    variation h₁ h₁p (right.trans (min_le_left ..)) α A B h 1 hα sep hA hB hh gap (by norm_num),
    variance h₁ h₁p (right.trans (min_le_right ..)) α A B h hα sep hA hB hh gap,
    eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr hα) (by norm_num : (0:ℝ)<2) 1,
    eventually_ge_atTop 2] with d grid base variation variance grow hd
  intro T above Ω _ μ _ cfg hp hc ε N prior win β σ law
  obtain ⟨⟨b,hN⟩,Nbig⟩ := (baseHorizon_spec α d).1.1
  change N = 2^b at hN
  have Np : 0 < N := hN ▸ Nat.two_pow_pos _
  have Tp := Np.trans above
  have terminal := Nat.log2_self_le Tp.ne'
  have logN : Real.exp (α*d) ≤ Real.log N := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr Np)).mpr Nbig.le
  rw [pow_one,← Real.exp_nat_mul,mul_comm (d:ℝ) α] at grow
  have d2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ha : 2*ε ≤ 1/4 := by
    dsimp [ε]; rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  have diff (p : ℕ) (low : N ≤ 2^p) (high : 2^p ≤ T) :
      |β (2^p)-β (2^T.log2)| ≤ 16*((2^p:ℕ):ℝ)^(2*ε-1/2) := by
    have logs := logN.trans (Real.log_le_log (Nat.cast_pos.mpr Np) (Nat.cast_le.mpr low))
    have loc : (d:ℝ)^(-(1:ℝ))*Real.exp (α*d) ≤ Real.log (2^p:ℕ) := by
      rw [Real.rpow_neg (by positivity),Real.rpow_one]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by linarith))).trans logs
    have ident : 2^(T.log2-p)*2^p=2^T.log2 := by rw [← pow_add,Nat.sub_add_cancel ((Nat.le_log2 Tp.ne').mpr high)]
    have dvar := variation T (2^p) (by linarith : 2 ≤ Real.log (2^p:ℕ)) loc hp hc prior win (T.log2-p) (ident ▸ terminal)
    simpa only [ident] using dvar
  refine ⟨((variance T hp hc prior win).2.1 _ Nat.one_le_two_pow terminal).2,?_,?_⟩
  · obtain ⟨_,Q,hQ,walk,br,tests⟩ := base hp
    let := hQ
    obtain ⟨M,hM,stream,bm,joint,_⟩ := fresh_suffix_path_coupling hp hc (by omega) walk br 0
    refine ⟨M,⟨hM,stream,bm⟩,?_⟩
    intro n n₂ large nN
    have np : 0 < n := by omega
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast np
    have localLaw := tests n (by simpa only [one_mul] using large) nN
    let E := {w : Path d × BrownianTrajectory d | ∃ j ≤ N,
      ((max n j:ℕ):ℝ)^(2/5:ℝ) < ‖w.1 j-(β N/Real.sqrt d) • w.2 j‖}
    have baseTail : M {w | ∃ j ≤ n, (n:ℝ)^(0.4:ℝ) < ‖intervalEndpoint cfg 0 j w.1-(β N/Real.sqrt d) • w.2 j‖} ≤
        ENNReal.ofReal (Real.exp (-(Real.log (2*n))^2/4)) := by
      apply (measure_mono (t:=(fun w => (intervalPath cfg 0 w.1,w.2)) ⁻¹' E) ?_).trans
        ((Measure.le_map_apply joint.aemeasurable _).trans (by rw [joint.map_eq]; exact localLaw))
      rintro w ⟨j,hj,bad⟩
      exact ⟨j,hj.trans nN,by simpa only [max_eq_left hj,show (2/5:ℝ)=0.4 by norm_num,intervalEndpoint] using bad⟩
    have ndiff := diff b hN.le (hN ▸ above.le)
    rw [← hN] at ndiff
    have corr := test_coefficient_replacement (by omega : 0 < d) n₂ nN ha ndiff bm
    have order := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num : (0.4:ℝ) ≤ 0.46)
    have bd := combine_comparisons M (fun w j => intervalEndpoint cfg 0 j w.1)
      (fun w j => (β N/Real.sqrt d) • w.2 j) (fun w j => σ • w.2 j) n ((n:ℝ)^(0.4:ℝ)) (80000*(n:ℝ)^(0.4:ℝ))
    have lo := Real.log_nonneg n1
    have logs : Real.log n ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (Nat.cast_pos.mpr np) (by linarith)
    have et : Real.exp (-(Real.log (2*n))^2/4) ≤ 322*Real.exp (-(Real.log n)^2/32000) := by
      apply (Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
      linarith only [pow_le_pow_left₀ lo logs 2,sq_nonneg (Real.log n)]
    apply (measure_mono ?_).trans (bd.trans ((add_le_add (baseTail.trans (ENNReal.ofReal_le_ofReal et)) corr).trans (common_slab_failure np le_rfl)))
    rintro w ⟨j,hj,bad⟩; exact ⟨j,hj,by linarith only [bad,order,Real.rpow_nonneg (Nat.cast_nonneg n) (0.46:ℝ)]⟩
  · intro l m stop
    let p := l+1+b
    have two : 2*m=2^p := by dsimp only [m,p]; rw [hN,pow_add,pow_succ]; ring
    have nm : N ≤ m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have mp := Np.trans_le nm
    have above' : N < 2*m := by omega
    obtain ⟨_,M,hM,stream,bm,tests⟩ := grid (2*m) above' hp hc
      (fun j hj => prior j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,by have := (Finset.mem_Ioc.mp hj).2; omega⟩))
      (fun q hq lim => win q hq (lim.trans stop)) m
    refine ⟨M,⟨hM,stream,bm⟩,?_⟩
    have biggest : 2^(2*m).log2=2*m := by rw [two,Nat.log2_eq_log_two,Nat.log_pow (by decide : 1<2)]
    change M {w | ∃ j ≤ 2*m, ((2*m:ℕ):ℝ)^(0.46:ℝ) <
      ‖intervalEndpoint cfg m j w.1-(β (2^(2*m).log2)/Real.sqrt d) • w.2 j‖} ≤ _ at tests
    rw [biggest] at tests
    have mdiff := diff p (two ▸ above'.le) (two ▸ stop)
    rw [← two] at mdiff
    have m₂ : 2 ≤ m := by
      have h : 1 < (N:ℝ) := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans Nbig
      exact (show 2 ≤ N by exact_mod_cast h).trans nm
    have corr := test_coefficient_replacement (by omega : 0 < d) m₂ (by omega : m ≤ 2*m) ha mdiff bm
    have R := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0.46:ℝ) ≤ 1)
    rw [Real.rpow_one] at R
    have order := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ m by exact_mod_cast mp) (by norm_num : (0.4:ℝ) ≤ 0.46)
    have bound := combine_comparisons M (fun w j => intervalEndpoint cfg m j w.1) (fun w j => (β (2*m)/Real.sqrt d) • w.2 j)
      (fun w j => σ • w.2 j) m (((2*m:ℕ):ℝ)^(0.46:ℝ)) (80000*(m:ℝ)^(0.4:ℝ))
    have cost : ((2*m:ℕ):ℝ)^(0.46:ℝ)+80000*(m:ℝ)^(0.4:ℝ) ≤ 80002*(m:ℝ)^(0.46:ℝ) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
      linarith only [mul_le_mul_of_nonneg_right R (Real.rpow_nonneg (Nat.cast_nonneg m) (0.46:ℝ)),order]
    apply (measure_mono ?_).trans (bound.trans ((add_le_add ((measure_mono ?_).trans tests) corr).trans (common_slab_failure mp (by omega : m ≤ 2*m))))
    · rintro w ⟨j,hj,bad⟩; exact ⟨j,hj,cost.trans_lt bad⟩
    · rintro w ⟨j,hj,bad⟩; exact ⟨j,by omega,bad⟩

end Capacity.Paper62
