import Paper62.FinalSlabEstimates
import Paper62.InductionVariance

/-! The finite-base comparison with the terminal dyadic coefficient of Section 5.
A single coupling works for every observation up to N. The bound keeps the
spatial scale at short times and implies the unscaled power threshold from d⁴. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace Capacity.Paper62

/-- For n ≥ d⁴ the spatial radius costs at most n^(1/8), leaving a positive
power of n to absorb the logarithms in the base comparison. -/
theorem base_common_comparison_scale :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → d^4 ≤ n →
      3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6+
        80000*(n:ℝ)^(0.4:ℝ) ≤ (n:ℝ)^(0.46:ℝ) := by
  let C : ℝ := 6000000000000*64
  have cp : 0<C := by dsimp [C]; norm_num
  have grow := (isLittleO_log_rpow_rpow_atTop 6 (by norm_num : (0:ℝ)<1/600)).bound (inv_pos.mpr cp)
  obtain ⟨X,hX⟩ := eventually_atTop.mp grow
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.06)).eventually_ge_atTop 160000)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max X Y),
    eventually_ge_atTop 1] with d big hd
  intro n n₂ dn
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast n₂
  have np : 0 < (n:ℝ) := by linarith
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have x : (d:ℝ)^4 ≤ n := by exact_mod_cast dn
  have large : max X Y ≤ (n:ℝ) :=
    big.trans ((le_self_pow₀ d1 (by decide : (4:ℕ) ≠ 0)).trans x)
  have rad : unitVolumeRadius d ≤ (n:ℝ)^(1/8:ℝ) := by
    have r := normalized_ball_radius_upper hd (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius hd 0)
    have bound := Real.rpow_le_rpow (by positivity) x (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast (d:ℝ) 4,← Real.rpow_mul (Nat.cast_nonneg d),
      show ((4:ℕ):ℝ)*(1/8:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow] at bound
    linarith [Real.sqrt_nonneg (d:ℝ)]
  have lp := Real.log_nonneg (show (1:ℝ) ≤ n by linarith)
  have l₂ : Real.log (2*n) ≤ 2*Real.log n := by
    rw [Real.log_mul (by norm_num) np.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) n2]
  have logbound := hX (n:ℝ) ((le_max_left ..).trans large)
  change ‖Real.log (n:ℝ)^(6:ℝ)‖ ≤ C⁻¹*‖(n:ℝ)^(1/600:ℝ)‖ at logbound
  rw [show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg lp _),
    Real.norm_of_nonneg (Real.rpow_nonneg np.le _)] at logbound
  have small : C*(Real.log n)^6 ≤ (n:ℝ)^(1/600:ℝ) := by
    simpa only [← mul_assoc,mul_inv_cancel₀ cp.ne',one_mul] using mul_le_mul_of_nonneg_left logbound cp.le
  have term : 6000000000000*Real.log (2*n)^6 ≤ (n:ℝ)^(1/600:ℝ) := by
    apply le_trans _ small
    have step := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ (2:ℝ)*n by linarith)) l₂ 6
    rw [mul_pow] at step
    dsimp only [C]
    linarith only [step]
  have first : 2*(3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6) ≤ (n:ℝ)^(0.46:ℝ) := by
    calc
      _ = unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*(6000000000000*Real.log (2*n)^6) := by ring
      _ ≤ (n:ℝ)^(1/8:ℝ)*(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/600:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right rad (by positivity)) term (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add np,← Real.rpow_add np]; norm_num
  have second : 2*(80000*(n:ℝ)^(0.4:ℝ)) ≤ (n:ℝ)^(0.46:ℝ) := by
    have bound : 160000 ≤ (n:ℝ)^(0.06:ℝ) := hY _ ((le_max_right ..).trans large)
    rw [show (0.46:ℝ)=0.06+0.4 by norm_num, Real.rpow_add np]
    linarith only [mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg np.le (0.4:ℝ))]
  linarith only [first,second]

/-- One joint law on the entire proposal stream, at the coefficient fixed by T.
The first estimate includes every base horizon and the second is its sharper
power-threshold consequence on the same law. -/
theorem base_common_horizon_comparison.{u} :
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
      σ ∈ Icc 0.1 0.4 ∧ ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧ StandardBrownianMotion (fun t w => w.2 t) M ∧
        ∀ n : ℕ, 2≤n → n≤N →
        (M {w | ∃ j ≤ n, 3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6+
          80000*(n:ℝ)^(0.4:ℝ) < ‖intervalEndpoint cfg 0 j w.1-σ • w.2 j‖} ≤
          ENNReal.ofReal (7*Real.exp (-(Real.log (2*n))^2))) ∧
        (d^4 ≤ n → M {w | ∃ j ≤ n, (n:ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg 0 j w.1-σ • w.2 j‖} ≤
          ENNReal.ofReal (7*Real.exp (-(Real.log (2*n))^2))) := by
  obtain ⟨H,hH,base⟩ := first_slab_at_limiting_coefficient.{u}
  obtain ⟨_,J,_,hJ,variance⟩ := induction_variance_estimates.{u}
  refine ⟨min H J,lt_min hH hJ,?_⟩
  intro h₁ h1 low α A B h pos sep hA hB hh gap
  filter_upwards [base h₁ h1 (low.trans (min_le_left ..)) α pos sep,
    variance h₁ h1 (low.trans (min_le_right ..)) α A B h pos sep hA hB hh gap,
    base_common_comparison_scale,eventually_ge_atTop 1] with d base variation absorb hd
  intro T above Ω _ μ _ cfg hp hc ε N prior win β σ
  obtain ⟨b,hN⟩ := (baseHorizon_spec α d).1.1.1
  change N = 2^b at hN
  have Np : 0 < N := hN ▸ Nat.two_pow_pos _
  have Tp := Np.trans above
  have terminal := Nat.log2_self_le Tp.ne'
  have same : 2^(T.log2-b)*N = 2^T.log2 := by
    rw [hN,← pow_add,Nat.sub_add_cancel ((Nat.le_log2 Tp.ne').mpr (hN ▸ above.le))]
  obtain ⟨var,band,_⟩ := variation T hp hc prior win
  have diff : |β N-Real.sqrt d*σ| ≤ 16*(N:ℝ)^(2*ε-1/2) := by
    have root := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd : 0<(d:ℝ))
    dsimp only [σ]
    rw [mul_div_cancel₀ _ root.ne']
    have sum := var (T.log2-b) (same ▸ terminal)
    change (∑ j ∈ Finset.range (T.log2-b), |β (2^(j+1)*N)-β (2^j*N)|) ≤ _ at sum
    have dist := dist_le_range_sum_dist (fun j : ℕ => β (2^j*N)) (T.log2-b)
    simp only [Real.dist_eq,pow_zero,one_mul,same] at dist
    exact dist.trans ((Finset.sum_le_sum (fun j _ => (abs_sub_comm (β (2^j*N)) (β (2^(j+1)*N))).le)).trans sum)
  have expSmall : 2*ε ≤ 1/4 := by
    dsimp [ε]; rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨M,prob,walk,br,tail⟩ := base hp hc (2*ε) σ expSmall diff
  refine ⟨(band _ Nat.one_le_two_pow terminal).2,M,prob,walk,br,?_⟩
  intro n n₂ nN
  refine ⟨tail n n₂ nN,fun large => (measure_mono ?_).trans (tail n n₂ nN)⟩
  rintro w ⟨j,hj,bad⟩
  exact ⟨j,hj,(absorb n n₂ large).trans_lt bad⟩

end Capacity.Paper62
