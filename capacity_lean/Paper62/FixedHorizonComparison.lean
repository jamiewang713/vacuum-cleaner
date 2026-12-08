import Paper62.RoundedBlockComparison
import Paper62.LocalDyadicVariance
import Paper62.FixedCoefficientBudget

/-! The fixed-horizon Brownian comparison on p. 19 at the largest dyadic length. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

theorem induction_common_horizon_comparison.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T n : ℕ, baseHorizon α d < n → n ≤ T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (∀ j ∈ Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      ∀ s : ℕ, let m : ℕ := 2^T.log2
      let σ := Real.sqrt ((∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0)/m)/Real.sqrt d
      σ ∈ Icc 0.1 0.4 ∧ ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
        StandardBrownianMotion (fun t w => w.2 t) M ∧
        M {w | ∃ j ≤ n, (n:ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg s j w.1-σ • w.2 j‖} ≤
          ENNReal.ofReal (322*Real.exp (-(Real.log n)^2/32000)) := by
  obtain ⟨H,hH,grid⟩ := induction_rounded_block_comparison.{u}
  obtain ⟨G,hG,localVar⟩ := induction_local_dyadic_coefficient.{u}
  obtain ⟨c,F,_,hF,variance⟩ := induction_variance_estimates.{u}
  refine ⟨min H (min G F),lt_min hH (lt_min hG hF),?_⟩
  intro h₁ h₁p small α A B h hα sep hA hB hh gap
  have small' := small.trans (min_le_right H (min G F))
  filter_upwards [grid h₁ h₁p (small.trans (min_le_left ..)) α A B h hα sep hA hB hh gap,
    localVar h₁ h₁p (small'.trans (min_le_left ..)) α A B h 1 hα sep hA hB hh gap (by norm_num),
    variance h₁ h₁p (small'.trans (min_le_right ..)) α A B h hα sep hA hB hh gap,
    free_window_log_size hα (10^9) (by positivity),eventually_ge_atTop 2] with d grid localVar variance size hd
  intro T n hn nT Ω _ μ _ cfg hp hc ε prior windows s m σ
  let x := Real.log n
  let z := Real.log (2*(n:ℝ))
  let j₀ := ⌊(3/4)*(x/Real.log 2)⌋₊
  let b : ℕ := 2^j₀
  let β (j : ℕ) := Real.sqrt ((∫ Y, ‖Y j‖^2 ∂poissonGreedyLaw μ cfg 0)/j)
  have np : 0 < n := (Nat.zero_le _).trans_lt hn
  have mp : 0 < m := Nat.two_pow_pos _
  have Tp := np.trans_le nT
  have mn : m ≤ T := Nat.log2_self_le Tp.ne'
  have big : 10^12*((d:ℝ)+1) ≤ x := by nlinarith only [size n hn,Nat.cast_nonneg (α:=ℝ) d]
  have xl : 10^12 ≤ x := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have bn := (induction_block_scales (by omega : 0 < d) big).2.1
  change b ≤ n at bn
  have amax : 2*ε ≤ 1/500 := by
    dsimp only [ε]; rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨logb,space⟩ := fixed_coefficient_budget np xl
  change 0.7*x ≤ Real.log b at logb
  have expSmall : Real.exp (α*d) ≤ x := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr np)).mpr ((baseHorizon_spec α d).1.1.2.trans (Nat.cast_lt.mpr hn)).le
  have loc : (d:ℝ)^(-(1:ℝ))*Real.exp (α*d) ≤ Real.log b := by
    rw [Real.rpow_neg (by positivity),Real.rpow_one,inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have d2 : (2:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [expSmall,logb,xl,mul_le_mul_of_nonneg_left d2 (show 0 ≤ Real.log b by linarith)]
  let l := T.log2-j₀
  have same : 2^l*b=m := by
    dsimp only [l,b,m]
    rw [← pow_add,Nat.sub_add_cancel ((Nat.le_log2 Tp.ne').mpr (bn.trans nT))]
  have diff := localVar T b (by linarith : 2 ≤ Real.log b) loc hp hc prior windows l (same ▸ mn)
  rw [same] at diff
  change |β b-β m| ≤ _ at diff
  refine ⟨((variance T hp hc prior windows).2.1 m mp mn).2,?_⟩
  obtain ⟨_,M,hM,stream,br,smallErr⟩ := grid n hn hp hc
    (fun j hj => prior j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,
      (Finset.mem_Ioc.mp hj).2.trans (Nat.sub_le_sub_right nT 1)⟩))
    (fun q hq lim => windows q hq (lim.trans nT)) s
  refine ⟨M,hM,stream,br,?_⟩
  have zlog : z=Real.log 2+x := Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr np.ne')
  have z₂ : 2 ≤ z := by linarith [Real.log_two_gt_d9]
  let U := Real.exp 1*(64*Real.sqrt (n*z^2))
  have maxB := brownian_slab_max_tail (F:=Prod.snd) br (by omega : 0 < d) np (p:=z^2) (by nlinarith only [z₂,sq_nonneg (z-1)])
  let A₁ := {w : (ℕ → Ω) × BrownianTrajectory d | ∃ j ≤ n, (n:ℝ)^(0.45:ℝ) <
    ‖intervalEndpoint cfg s j w.1-(β b/Real.sqrt d) • w.2 j‖}
  let A₂ := {w : (ℕ → Ω) × BrownianTrajectory d | ∃ j ≤ n, U < ‖(Real.sqrt d)⁻¹ • w.2 j‖}
  apply (measure_mono (t:=A₁ ∪ A₂) ?_).trans ((measure_union_le ..).trans ((add_le_add smallErr maxB).trans ?_))
  · rintro w ⟨j,hj,far⟩
    by_contra good
    let v := intervalEndpoint cfg s j w.1
    let g := (Real.sqrt d)⁻¹ • w.2 j
    have rep (y : ℝ) : y • g=(y/Real.sqrt d) • w.2 j := by rw [div_eq_mul_inv]; exact smul_smul ..
    have h₁' : ‖v-β b • g‖ ≤ (n:ℝ)^(0.45:ℝ) := by
      rw [rep]; exact le_of_not_gt fun h => good (Or.inl ⟨j,hj,h⟩)
    have h₂ : ‖g‖ ≤ U := le_of_not_gt fun h => good (Or.inr ⟨j,hj,h⟩)
    have e := norm_sub_le_norm_sub_add_norm_sub v (β b • g) (β m • g)
    rw [← sub_smul,norm_smul,Real.norm_eq_abs] at e
    change _ < ‖v-(β m/Real.sqrt d) • w.2 j‖ at far
    rw [← rep] at far
    exact far.not_ge (e.trans ((add_le_add h₁' (mul_le_mul diff h₂ (norm_nonneg _) (by positivity))).trans (space amax)))
  · have et : Real.exp (-z^2) ≤ Real.exp (-x^2/32000) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [pow_le_pow_left₀ (show 0 ≤ x by linarith) (show x ≤ z by linarith [Real.log_two_gt_d9]) 2,sq_nonneg x]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change 321*Real.exp (-x^2/32000)+Real.exp (-z^2) ≤ _
    linarith

/-- The terminal case of the common-coefficient comparison. -/
theorem induction_fixed_horizon_comparison.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      ∀ s : ℕ, let m : ℕ := 2^n.log2
      let σ := Real.sqrt ((∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0)/m)/Real.sqrt d
      σ ∈ Icc 0.1 0.4 ∧ ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
        StandardBrownianMotion (fun t w => w.2 t) M ∧
        M {w | ∃ j ≤ n, (n:ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg s j w.1-σ • w.2 j‖} ≤
          ENNReal.ofReal (322*Real.exp (-(Real.log n)^2/32000)) := by
  obtain ⟨H,hH,all⟩ := induction_common_horizon_comparison.{u}
  refine ⟨H,hH,?_⟩
  intro h₁ h₁p small α A B h hα sep hA hB hh gap
  filter_upwards [all h₁ h₁p small α A B h hα sep hA hB hh gap] with d cmp
  intro n hn Ω _ μ _ cfg hp hc
  exact cmp n n hn le_rfl hp hc

end Capacity.Paper62
