import Paper62.TestSlabPasting
import Paper62.TestObservation
import Paper62.TestEnvelope
import Paper62.FreshTestTransfer
import Paper62.BaseCapacityTest

/-! Lemma 5.2, with a common diffusion coefficient on the entire test horizon. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Capacity.Paper62

theorem lemma_five_two_common.{u} :
    ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T S : ℕ, baseHorizon α d < T → 2*S < T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      let N := baseHorizon α d
      (∀ j ∈ Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      let Mstar : ℕ := 2^T.log2
      let σ := Real.sqrt ((∫ Y, ‖Y Mstar‖^2 ∂poissonGreedyLaw μ cfg 0)/Mstar)/Real.sqrt d
      σ ∈ Icc (0.1:ℝ) 0.4 ∧ ∀ s : ℕ, ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d),
        IsProbabilityMeasure M ∧ HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
        StandardBrownianMotion (fun t w => w.2 t) M ∧ IndepFun (fun w => fun j : Fin s => w.1 j.val) Prod.snd M ∧
        ∀ u : ℕ, 2 ≤ u → u ≤ S → (d:ℝ) ≤ Real.log u →
          M {w | ∃ j ≤ S, C*((max u j:ℕ):ℝ)^(0.48:ℝ) < ‖intervalEndpoint cfg s j w.1-σ • w.2 j‖} ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log u)^2)) := by
  let L := 1000*∑' j : ℕ, ((j:ℝ)^2)⁻¹
  let C : ℝ := max (10^11) L
  have coff : (10:ℝ)^11 ≤ C := le_max_left .. 
  obtain ⟨J,hJ,paste⟩ := capacity_test_pasted_law.{u}
  refine ⟨1/12800000,C,J,by norm_num,by linarith,hJ,?_⟩
  intro h₁ h₁p small α A B h hα sep hA hB hh gap
  filter_upwards [paste h₁ h₁p small α A B h hα sep hA hB hh gap,
    eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr hα) (show (0:ℝ)<1 by norm_num) 1,
    eventually_ge_atTop (10^8:ℕ)] with d paste grow dim
  intro T S above stop Ω _ μ _ cfg hp hc ε N prior win
  have hd : 0 < d := by omega
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨range,Q,hQ,walk,br,baseTest,slabs⟩ := paste T S above stop.le hp hc prior win
  let := hQ
  let σ := Real.sqrt ((∫ Y, ‖Y (2^T.log2)‖^2 ∂poissonGreedyLaw μ cfg 0)/(2^T.log2:ℕ))/Real.sqrt d
  refine ⟨range,?_⟩
  intro s
  obtain ⟨M,hM,sWalk,sBr,ind,transfer⟩ := fresh_test_transfer hp hc hd walk br s
  refine ⟨M,hM,sWalk,sBr,ind,?_⟩
  intro u hu uS dx
  rw [one_mul,pow_one,← Real.exp_nat_mul,mul_comm (d:ℝ) α] at grow
  have dExp : (d:ℝ) ≤ Real.exp (α*d) := grow
  obtain ⟨⟨b,eqN⟩,Nbig⟩ := (baseHorizon_spec α d).1.1
  have expN : Real.exp d ≤ N := (Real.exp_le_exp.mpr dExp).trans Nbig.le
  have N₂ : 2 ≤ N := by
    have e : 1 < (N:ℝ) := (Real.one_lt_exp_iff.mpr dp).trans_le expN
    exact_mod_cast e
  have up : 0 < u := by omega
  have large : (10:ℝ)^8 ≤ Real.log u := (by exact_mod_cast dim : (10:ℝ)^8 ≤ d).trans dx
  let E (w : (ℕ → Ω) × BrownianTrajectory d) (j : ℕ) := intervalEndpoint cfg 0 j w.1-σ • w.2 j
  have bound := test_envelope_of_prefix_tails Q E up uS large (by
    intro n un nS
    have np := up.trans_le un
    have loglo := Real.log_le_log (Nat.cast_pos.mpr up) (Nat.cast_le.mpr un : (u:ℝ) ≤ n)
    have expn : Real.exp d ≤ n := (Real.exp_le_exp.mpr (dx.trans loglo)).trans_eq (Real.exp_log (Nat.cast_pos.mpr np))
    apply test_observation_tail Q E np eqN (large.trans loglo) (capacity_test_early_prefix hd np (dx.trans loglo) hp hc walk br range)
    · intro v _
      apply baseTest v (le_min (hu.trans un) N₂) _ (min_le_right ..)
      simpa only [v,Nat.cast_min] using le_min expn expN
    · intro l m mn _; exact slabs l (mn.trans_le nS))
  rw [transfer σ (fun j => C*((max u j:ℕ):ℝ)^(0.48:ℝ)) S]
  apply (measure_mono ?_).trans (bound.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro w ⟨j,hj,far⟩
    exact ⟨j,hj,(mul_le_mul_of_nonneg_right coff (by positivity)).trans_lt far⟩
  · change L*Real.exp _ ≤ C*Real.exp _
    rw [show -(Real.log u)^2/12800000 = -(1/12800000)*(Real.log u)^2 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le

/-- The scale condition of Lemma 5.2(2), with the same explicit coefficient. -/
theorem lemma_five_two_dyadic.{u} :
    ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h K : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T S : ℕ, baseHorizon α d < T → 2*S < T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      let N := baseHorizon α d
      (∀ j ∈ Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      let Mstar : ℕ := 2^T.log2
      let σ := Real.sqrt ((∫ Y, ‖Y Mstar‖^2 ∂poissonGreedyLaw μ cfg 0)/Mstar)/Real.sqrt d
      σ ∈ Icc (0.1:ℝ) 0.4 ∧ ∀ s : ℕ, ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d),
        IsProbabilityMeasure M ∧ HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
        StandardBrownianMotion (fun t w => w.2 t) M ∧ IndepFun (fun w => fun j : Fin s => w.1 j.val) Prod.snd M ∧
        ∀ u : ℕ, 2 ≤ u → u ≤ S → (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log u →
          M {w | ∃ j ≤ S, C*((max u j:ℕ):ℝ)^(0.48:ℝ) < ‖intervalEndpoint cfg s j w.1-σ • w.2 j‖} ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log u)^2)) := by
  obtain ⟨c,C,J,hc₀,hC,hJ,test⟩ := lemma_five_two_common.{u}
  refine ⟨c,C,J,hc₀,hC,hJ,?_⟩
  intro h₁ h₁p small α A B h K hα sep hA hB hh gap
  let k := max 1 K
  filter_upwards [test h₁ h₁p small α A B h hα sep hA hB hh gap,
    eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr hα) (show (0:ℝ)<1 by norm_num) (⌈k⌉₊+1),
    eventually_ge_atTop 2] with d test grow dim
  intro T S above stop Ω _ μ _ cfg hp hc ε N prior win
  have hd : 0 < d := by omega
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have weaker {u : ℕ} (h : (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log u) :
      (d:ℝ)^(-k)*Real.exp (α*d) ≤ Real.log u :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le d1 (neg_le_neg (le_max_right ..))) (Real.exp_pos _).le).trans h
  obtain ⟨range,all⟩ := test T S above stop hp hc prior win
  refine ⟨range,fun s => ?_⟩
  obtain ⟨M,hM,walk,br,ind,estimate⟩ := all s
  refine ⟨M,hM,walk,br,ind,?_⟩
  intro u hu uS scale
  have power : (d:ℝ)^k ≤ (d:ℝ)^⌈k⌉₊ := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le d1 (Nat.le_ceil k)
  rw [one_mul,pow_succ,← Real.exp_nat_mul,mul_comm (d:ℝ) α] at grow
  have dk := weaker scale
  rw [Real.rpow_neg dp.le,inv_mul_eq_div] at dk
  have dx : (d:ℝ) ≤ Real.log u := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos dp k)
    apply (mul_le_mul_of_nonneg_left power dp.le).trans
    rw [mul_comm]; exact grow.trans ((div_le_iff₀ (Real.rpow_pos_of_pos dp k)).mp dk)
  exact estimate u hu uS dx

/-- Existential form used when only the coefficient's bounds are needed. -/
theorem lemma_five_two.{u} :
    ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h K : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T S : ℕ, baseHorizon α d < T → 2*S < T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      let N := baseHorizon α d
      (∀ j ∈ Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      ∃ σ ∈ Icc (0.1:ℝ) 0.4, ∀ s : ℕ, ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d),
        IsProbabilityMeasure M ∧ HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
        StandardBrownianMotion (fun t w => w.2 t) M ∧ IndepFun (fun w => fun j : Fin s => w.1 j.val) Prod.snd M ∧
        ∀ u : ℕ, 2 ≤ u → u ≤ S → (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log u →
          M {w | ∃ j ≤ S, C*((max u j:ℕ):ℝ)^(0.48:ℝ) < ‖intervalEndpoint cfg s j w.1-σ • w.2 j‖} ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log u)^2)) := by
  obtain ⟨c,C,J,hc₀,hC,hJ,test⟩ := lemma_five_two_dyadic.{u}
  refine ⟨c,C,J,hc₀,hC,hJ,?_⟩
  intro h₁ h₁p small α A B h K hα sep hA hB hh gap
  filter_upwards [test h₁ h₁p small α A B h K hα sep hA hB hh gap] with d test
  intro T S above stop Ω _ μ _ cfg hp hc ε N prior win
  have res := test T S above stop hp hc prior win
  exact ⟨_,res.1,res.2⟩

end Capacity.Paper62
