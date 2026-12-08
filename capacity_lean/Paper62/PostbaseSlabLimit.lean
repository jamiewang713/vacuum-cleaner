import Paper62.FinalSlabEstimates

/-! The physical coefficient on each independent dyadic slab after the
finite-horizon base. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Capacity.Paper62

theorem postbase_slabs_at_limiting_coefficient.{u} :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A B h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      let N := baseHorizon α d
      let ε := 1/(1000*((d:ℝ)+B+1))
      let β (m : ℕ) := Real.sqrt ((∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0)/m)
      (∀ j : ℕ, d^100≤j → poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      (∀ T, earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1)))) →
      ∀ a σ : ℝ, a≤1/4 → (∀ k : ℕ, |β (2^k*N)-Real.sqrt d*σ|≤16*((2^k*N:ℕ):ℝ)^(a-1/2)) →
      ∀ l : ℕ, let m := 2^l*N
      ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧ StandardBrownianMotion (fun t w => w.2 t) M ∧
        M {w | ∃ j ≤ m, 80002*(m:ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg m j w.1-σ • w.2 j‖} ≤
          ENNReal.ofReal (323*Real.exp (-(Real.log m)^2/32000)) := by
  obtain ⟨h₀,h0,grid⟩ := induction_fixed_horizon_comparison.{u}
  refine ⟨h₀,h0,?_⟩
  intro h₁ h1 small α A B h pos sep A0 B0 hp gap
  filter_upwards [grid h₁ h1 small α A B h pos sep A0 B0 hp gap,eventually_ge_atTop 1] with d grid hd
  intro Ω _ μ _ cfg poisson hc N ε β returns windows a σ ha tail l m
  obtain ⟨⟨b,pow⟩,Nbig⟩ := (baseHorizon_spec α d).1.1
  change N=2^b at pow
  have np : 2≤N := by
    have e : 1<(N:ℝ) := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans Nbig
    exact_mod_cast e
  have nm : N≤m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have m₂ := np.trans nm
  have mp : 0<m := by omega
  obtain ⟨_,M,hM,walk,br,test⟩ := grid (2*m) (by omega) poisson hc
    (fun j hj => returns j (Finset.mem_Ioc.mp hj).1.le) (windows (2*m)) m
  have two : 2*m=2^(l+1+b) := by dsimp only [m]; rw [pow,pow_add,pow_succ]; ring
  have index : 2^(2*m).log2=2*m := by rw [two,Nat.log2_eq_log_two,Nat.log_pow (by decide : 1<2)]
  change M {w | ∃ j ≤ 2*m, ((2*m:ℕ):ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg m j w.1-
    (β (2^(2*m).log2)/Real.sqrt d) • w.2 j‖} ≤ _ at test
  rw [index] at test
  have earlier : M {w | ∃ j ≤ m, ((2*m:ℕ):ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg m j w.1-
    (β (2*m)/Real.sqrt d) • w.2 j‖} ≤ ENNReal.ofReal (322*Real.exp (-(Real.log (2*m:ℕ))^2/32000)) := by
    apply (measure_mono ?_).trans test
    rintro w ⟨j,hj,far⟩; exact ⟨j,by omega,far⟩
  have step : 2^(l+1)*N=2*m := by dsimp only [m]; rw [pow_succ]; ring
  have dif := tail (l+1)
  rw [step] at dif
  have comp := slab_tail_at_limiting_coefficient hd m₂ (by omega : m≤2*m) ha dif br
    (fun w j => intervalEndpoint cfg m j w.1) earlier
  have one : (1:ℝ)≤m := by exact_mod_cast mp
  have coef : (2:ℝ)^(0.46:ℝ)≤2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (0.46:ℝ)≤1)
  have order := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (0.4:ℝ)≤0.46)
  have cost : ((2*m:ℕ):ℝ)^(0.46:ℝ)+80000*(m:ℝ)^(0.4:ℝ)≤80002*(m:ℝ)^(0.46:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
    linarith only [mul_le_mul_of_nonneg_right coef (Real.rpow_nonneg (Nat.cast_nonneg m) (0.46:ℝ)),order]
  refine ⟨M,hM,walk,br,(measure_mono ?_).trans (comp.trans ?_)⟩
  · rintro w ⟨j,hj,far⟩; exact ⟨j,hj,cost.trans_lt far⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,← ENNReal.ofReal_add (by positivity) (by positivity)]
  have logle : Real.log m≤Real.log (2*(m:ℝ)) := Real.log_le_log (Nat.cast_pos.mpr mp) (by linarith only [one])
  have sq := pow_le_pow_left₀ (Real.log_nonneg one) logle 2
  have first := Real.exp_le_exp.mpr (show -(Real.log (2*(m:ℝ)))^2/32000 ≤ -(Real.log m)^2/32000 by linarith only [sq])
  have second := Real.exp_le_exp.mpr (show -(Real.log (2*(m:ℝ)))^2 ≤ -(Real.log m)^2/32000 by linarith only [sq,sq_nonneg (Real.log m)])
  apply ENNReal.ofReal_le_ofReal
  linarith only [first,second]

end Capacity.Paper62
