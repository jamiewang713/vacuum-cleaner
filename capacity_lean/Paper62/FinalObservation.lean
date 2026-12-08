import Paper62.FinalPastedSlabs
import Paper62.TestObservation
import Paper62.CapacityTestPrefix
import Paper62.EntranceComparisonScales

/-! The maximal tail on the infinite joint law at every observation
time, including all times inside the first slab. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Capacity.Paper62

private theorem first_slab_cost {a x : ℝ} (one : 1≤a) (large : 2≤x) :
    3000000000000*a*x^(1/3:ℝ)*Real.log (2*x)^6+80000*x^(0.4:ℝ) ≤ 10^26*a*x^(0.48:ℝ) := by
  have xp : 0<x := by linarith
  have x1 : 1≤x := by linarith
  have ap : 0≤a := zero_le_one.trans one
  have logp : 0≤Real.log (2*x) := Real.log_nonneg (by linarith)
  have logs : Real.log (2*x) ≤ 101*x^(0.01:ℝ) := by
    rw [Real.log_mul (by norm_num) xp.ne',Real.rpow_def_of_pos xp]
    have e := Real.add_one_le_exp (Real.log x*0.01)
    linarith only [e,Real.log_two_lt_d9,Real.exp_pos (Real.log x*0.01)]
  have sixth := pow_le_pow_left₀ logp logs 6
  rw [mul_pow,← Real.rpow_mul_natCast xp.le] at sixth
  have comb : x^(1/3:ℝ)*x^((0.01:ℝ)*(6:ℕ)) ≤ x^(0.48:ℝ) := by
    rw [← Real.rpow_add xp]; apply Real.rpow_le_rpow_of_exponent_le x1; norm_num
  have first : 3000000000000*a*x^(1/3:ℝ)*Real.log (2*x)^6 ≤ 3000000000000*101^6*(a*x^(0.48:ℝ)) := calc
    _ ≤ 3000000000000*a*x^(1/3:ℝ)*(101^6*x^((0.01:ℝ)*(6:ℕ))) := mul_le_mul_of_nonneg_left sixth (by positivity)
    _ = (3000000000000*101^6*a)*(x^(1/3:ℝ)*x^((0.01:ℝ)*(6:ℕ))) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left comb (show 0≤3000000000000*101^6*a by positivity)
  have second := (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (0.4:ℝ)≤0.48)).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg xp.le (0.48:ℝ)) one)
  linarith only [first,second,mul_nonneg ap (Real.rpow_nonneg xp.le (0.48:ℝ))]

theorem horizon_maximal_tail_on_stream.{u} :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A B h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      let N := baseHorizon α d
      let ε := 1/(1000*((d:ℝ)+B+1))
      let β (m : ℕ) := Real.sqrt ((∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0)/m)
      (∀ j : ℕ, d^100≤j → poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      (∀ T, earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1)))) →
      ∀ a σ : ℝ, a≤1/4 → σ∈Icc (0.1:ℝ) 0.4 → (∀ k : ℕ, |β (2^k*N)-Real.sqrt d*σ|≤16*((2^k*N:ℕ):ℝ)^(a-1/2)) →
      ∀ H : Option ℕ, ∃ Q : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure Q ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) Q ∧ StandardBrownianMotion (fun t w => w.2 t) Q ∧
        ∀ n : ℕ, 2≤n → withinObservation H n → Q {w | ∃ j ≤ n, 10^26*unitVolumeRadius d*(n:ℝ)^(0.48:ℝ) <
          ‖intervalEndpoint cfg 0 j w.1-σ • w.2 j‖} ≤ ENNReal.ofReal (10^26*Real.exp (-(Real.log (2*n))^2/25600000)) := by
  obtain ⟨h₀,h0,paste⟩ := horizon_pasted_slab_tails.{u}
  refine ⟨h₀,h0,?_⟩
  intro h₁ h1 small α A B h pos sep A0 B0 hp gap
  filter_upwards [paste h₁ h1 small α A B h pos sep A0 B0 hp gap,
    eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr pos) (by norm_num : (0:ℝ)<1) 40,
    entrance_finite_comparison_scale,eventually_ge_atTop (10^8:ℕ)] with d paste grow scale dim
  intro Ω _ μ _ cfg poisson hc N ε β returns windows a σ ha band tail stop
  obtain ⟨Q,hQ,stream,br,base,step⟩ := paste poisson hc returns windows a σ ha tail stop
  refine ⟨Q,hQ,stream,br,?_⟩
  have hd : 0<d := by omega
  have d1 : (1:ℝ)≤d := by exact_mod_cast hd
  have dsq : 5≤Real.sqrt d := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)).mpr (by exact_mod_cast (show 25≤d by omega))
  have au : 1≤unitVolumeRadius d := by linarith only [unitVolumeRadius_ge_sqrt_div_five hd,dsq]
  obtain ⟨⟨b,pow⟩,Nbig⟩ := (baseHorizon_spec α d).1.1
  change N=2^b at pow
  have np : 0<N := pow ▸ Nat.two_pow_pos _
  have Np : 0<(N:ℝ) := Nat.cast_pos.mpr np
  rw [one_mul,← Real.exp_nat_mul,mul_comm (d:ℝ) α] at grow
  have dx : (d:ℝ)≤Real.exp (α*d) := (le_self_pow₀ d1 (by decide : 40≠0)).trans grow
  have logN := (Real.le_log_iff_exp_le Np).mpr Nbig.le
  have poly : (d:ℝ)^40≤N := grow.trans ((by linarith only [Real.add_one_le_exp (Real.exp (α*d))] : Real.exp (α*d)≤Real.exp (Real.exp (α*d))).trans Nbig.le)
  intro n n₂ valid
  have rp : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have n1 : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have lg := Real.log_nonneg n1
  let E (w : (ℕ → Ω) × BrownianTrajectory d) (j : ℕ) := intervalEndpoint cfg 0 j w.1-σ • w.2 j
  by_cases short : n≤N
  · apply (measure_mono ?_).trans ((base n n₂ short).trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro w ⟨j,hj,far⟩
      exact ⟨j,hj,(first_slab_cost au (Nat.cast_le.mpr n₂)).trans_lt far⟩
    · apply mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
      linarith only [sq_nonneg (Real.log (2*(n:ℝ)))]
  · have high : N≤n := by omega
    have dlog := (dx.trans logN).trans (Real.log_le_log Np (Nat.cast_le.mpr high))
    have large := (show (10:ℝ)^8≤d by exact_mod_cast dim).trans dlog
    have obs := test_observation_tail Q E (by omega : 0<n) pow large (capacity_test_early_prefix hd (by omega) dlog poisson hc stream br band) (by
      dsimp only
      rw [min_eq_right high]
      intro _
      have N₂ : 2≤N := by
        have gt : 1<(N:ℝ) := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans Nbig
        exact_mod_cast gt
      have scaleN := scale N poly
      have o := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤N by exact_mod_cast np) (by norm_num : (0.4:ℝ)≤0.46)
      have budget : 3000000000000*unitVolumeRadius d*(N:ℝ)^(1/3:ℝ)*Real.log (2*N)^6+80000*(N:ℝ)^(0.4:ℝ)≤80002*(N:ℝ)^(0.46:ℝ) := by
        rw [show (2/5:ℝ)=0.4 by norm_num] at scaleN
        linarith only [scaleN,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤26) (zero_le_one.trans au)) (sq_nonneg (Real.log (2*(N:ℝ)))),o,Real.rpow_nonneg Np.le (0.46:ℝ)]
      apply (measure_mono ?_).trans ((base N N₂ le_rfl).trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro w ⟨j,hj,far⟩; exact ⟨j,hj,budget.trans_lt far⟩
      have lelog : Real.log N≤Real.log (2*(N:ℝ)) := Real.log_le_log Np (by linarith only [Np])
      apply mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
      linarith only [pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast np : (1:ℝ)≤N)) lelog 2,sq_nonneg (Real.log N)]) (fun l lt _ => step l (fun s eq => lt.le.trans (valid s eq)))
    apply (measure_mono ?_).trans (obs.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro w ⟨j,hj,far⟩
      refine ⟨j,hj,lt_of_le_of_lt ?_ far⟩
      exact mul_le_mul_of_nonneg_right (by linarith only [au] : (10:ℝ)^11≤10^26*unitVolumeRadius d) (by positivity)
    · have sum : Real.log (2*(n:ℝ))≤2*Real.log n := by
        rw [Real.log_mul (by norm_num) rp.ne']; linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) (Nat.cast_le.mpr n₂)]
      have sl := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [n1] : 1≤2*(n:ℝ))) sum 2
      apply mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
      linarith only [sl]

theorem final_maximal_tail_on_stream.{u} :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A B h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      let N := baseHorizon α d
      let ε := 1/(1000*((d:ℝ)+B+1))
      let β (m : ℕ) := Real.sqrt ((∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0)/m)
      (∀ j : ℕ, d^100≤j → poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      (∀ T, earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1)))) →
      ∀ a σ : ℝ, a≤1/4 → σ∈Icc (0.1:ℝ) 0.4 → (∀ k : ℕ, |β (2^k*N)-Real.sqrt d*σ|≤16*((2^k*N:ℕ):ℝ)^(a-1/2)) →
      ∃ Q : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure Q ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) Q ∧ StandardBrownianMotion (fun t w => w.2 t) Q ∧
        ∀ n : ℕ, 2≤n → Q {w | ∃ j ≤ n, 10^26*unitVolumeRadius d*(n:ℝ)^(0.48:ℝ) <
          ‖intervalEndpoint cfg 0 j w.1-σ • w.2 j‖} ≤ ENNReal.ofReal (10^26*Real.exp (-(Real.log (2*n))^2/25600000)) := by
  obtain ⟨h₀,hp,run⟩ := horizon_maximal_tail_on_stream.{u}
  refine ⟨h₀,hp,?_⟩
  intro h₁ h1 small α A B h pos sep A0 B0 hh gap
  filter_upwards [run h₁ h1 small α A B h pos sep A0 B0 hh gap] with d paste
  intro Ω _ μ _ cfg poisson hc N ε β returns windows a σ ha band tail
  obtain ⟨Q,hQ,stream,br,est⟩ := paste poisson hc returns windows a σ ha band tail none
  exact ⟨Q,hQ,stream,br,fun n hn => est n hn (by simp [withinObservation])⟩

end Capacity.Paper62
