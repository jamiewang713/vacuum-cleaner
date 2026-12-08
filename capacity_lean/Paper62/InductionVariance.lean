import Paper62.VariancePropagation
import Paper62.InductionJoinMoment
import Paper62.RouteComparison

/-! The variance paragraph of Proposition 5.1 on the original Poisson walk. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

/-- The earlier H2 instances used by the joins through T, at the core index
100 b² strictly below the length being split. -/
def earlierCoreWindows {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cfg : Ω → Configuration d) (N T : ℕ) (A s₀ ε δ : ℝ) : Prop :=
  ∀ n : ℕ, N < n → n ≤ T →
    let b := ⌊Real.sqrt n/30⌋₊
    Real.exp (2*A*d) ≤ b → 100*b^2 < n →
      ∀ (o : Space d) (π : ProtectedPolicy d (ball o (4*(b:ℝ))) (Configuration d))
      (ν : Measure (Configuration d)) [IsProbabilityMeasure ν],
      (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2) ∈ failedCoreWindow o b s₀ δ ⌈(b:ℝ)^ε⌉₊} ≤
        ENNReal.ofReal (Real.exp (-(Real.log b)^2))

private theorem variance_base_error {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ a : ℝ, a ≤ 1/4 →
      3*unitVolumeRadius d*Real.exp (-c*d) + 16*(baseHorizon α d:ℝ)^(a-1/2) ≤
        3*unitVolumeRadius d*Real.exp (-(c/2)*d) := by
  have large := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (8*(c+1)/α^2)
  have dlarge := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/c)
  filter_upwards [large,dlarge,eventually_ge_atTop 25] with d threshold second hd
  intro a ha
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have low := (baseHorizon_spec α d).1.1.2
  have np := (Real.exp_pos _).trans low
  have logN := (Real.le_log_iff_exp_le np).mpr low.le
  have poly := Real.pow_div_factorial_le_exp (α*d) (by positivity) 2
  norm_num at poly
  have linear : 4*(c+1)*d ≤ Real.exp (α*d) := by
    have scale := (div_le_iff₀ (sq_pos_of_pos hα)).mp threshold
    nlinarith only [mul_le_mul_of_nonneg_right scale dp.le,poly]
  have cost : (baseHorizon α d:ℝ)^(a-1/2) ≤ Real.exp (-(c+1)*d) := by
    rw [Real.rpow_def_of_pos np]
    apply Real.exp_le_exp.mpr
    have lp := (Real.exp_pos _).le.trans logN
    nlinarith only [mul_le_mul_of_nonneg_left (show a-1/2 ≤ -(1/4:ℝ) by linarith) lp,logN,linear]
  have root : (5:ℝ) ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) dp.le).mpr (by exact_mod_cast hd)
  have ad : 1 ≤ unitVolumeRadius d := by linarith [unitVolumeRadius_ge_sqrt_div_five (by omega : 0<d)]
  have ed : (16:ℝ) ≤ Real.exp d := by
    have d25 : (25:ℝ) ≤ d := by exact_mod_cast hd
    linarith [Real.add_one_le_exp (d:ℝ)]
  have small : 16*(baseHorizon α d:ℝ)^(a-1/2) ≤ unitVolumeRadius d*Real.exp (-c*d) := by
    apply (mul_le_mul ed cost (Real.rpow_nonneg np.le _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,show (d:ℝ)+ -(c+1)*d= -c*d by ring]
    exact le_mul_of_one_le_left (Real.exp_pos _).le ad
  have absorb : 2 ≤ Real.exp (c/2*d) := by
    have cut := (div_le_iff₀ hc).mp second
    linarith [Real.add_one_le_exp (c/2*d)]
  have e := mul_le_mul_of_nonneg_right absorb (Real.exp_pos (-c*d)).le
  rw [← Real.exp_add,show c/2*(d:ℝ)+ -c*d= -(c/2)*d by ring] at e
  nlinarith only [small,mul_le_mul_of_nonneg_left e (unitVolumeRadius_pos d).le,
    mul_nonneg (unitVolumeRadius_pos d).le (Real.exp_pos (-c*d)).le]

/-- Total variation above the dyadic base, a uniform physical diffusion interval
and a second-moment bound at every integer through T. Both induction inputs
only use indices strictly smaller than T. -/
theorem induction_variance_estimates.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T : ℕ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let N := baseHorizon α d
      let ε := 1/(1000*((d:ℝ)+B+1))
      let a := 2*ε
      (∀ j ∈ Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      let V (m : ℕ) := ∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0
      let β (m : ℕ) := Real.sqrt (V m/m)
      (∀ k : ℕ, 2^k*N ≤ T → ∑ j ∈ Finset.range k, |β (2^(j+1)*N)-β (2^j*N)| ≤ 16*(N:ℝ)^(a-1/2)) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ T →
        |β m-unitVolumeRadius d*Real.sqrt (Real.Gamma (1+2/(d:ℝ)))| ≤ 3*unitVolumeRadius d*Real.exp (-c*d) ∧
        β m / Real.sqrt d ∈ Icc 0.1 0.4) ∧
      ∀ m : ℕ, m ≤ T → V m ≤ 0.16*d*m := by
  obtain ⟨c,H,hc,hH,base⟩ := ordinary_diffusion_coefficient_through_base.{u}
  refine ⟨c/2,H,half_pos hc,hH,?_⟩
  intro h₁ hp₁ hu α A B h hα small hA hB hh gap
  filter_upwards [base h₁ hp₁ hu α hα small,induction_join_estimates.{u} hα hA hB hh gap,
    route_diffusion_interval (half_pos hc),variance_base_error hα hc,eventually_ge_atTop 1] with d anchor joins interval cost hd
  intro T Ω _ μ _ cfg hp mcfg N ε a prior windows V β
  have np : 0 < N := by dsimp [N,baseHorizon]; positivity
  have pos (i : ℕ) : 0 ≤ V i := integral_nonneg fun _ => sq_nonneg _
  have expSmall : a ≤ 1/4 := by
    dsimp [a,ε]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  have joined (p q : ℕ) (large : N < p+q) (stop : p+q ≤ T) :
      |Real.sqrt (V (p+q))-Real.sqrt (V p+V q)| ≤ 2*((p+q:ℕ):ℝ)^a := by
    have run := joins 0 p q large hp mcfg
    have h₁' (j : ℕ) (hj : j ∈ Finset.Ioc (d^100) (min q (p+q-1))) :=
      prior j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,by have := (Finset.mem_Ioc.mp hj).2; omega⟩)
    have bound := (run h₁' (windows (p+q) large stop)).2
    have toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
    rw [ENNReal.toReal_ofReal (by positivity)] at toReal
    exact (ordinary_split_rms hp mcfg hd 0 p q).trans toReal
  have coef (m : ℕ) (hm : 1 ≤ m) (stop : m ≤ T) :
      |β m-unitVolumeRadius d*Real.sqrt (Real.Gamma (1+2/(d:ℝ)))| ≤ 3*unitVolumeRadius d*Real.exp (-(c/2)*d) :=
    (all_length_coefficient_error V pos np expSmall (anchor hp) joined m hm stop).trans (cost a expSmall)
  refine ⟨dyadic_coefficient_variation V pos np expSmall joined,fun m hm stop => ⟨coef m hm stop,interval _ (coef m hm stop)⟩,?_⟩
  intro m stop
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have zero : V 0 = 0 := by
      calc
        _ = ∫ _ : Path d, (0:ℝ) ∂poissonGreedyLaw μ cfg 0 := by
          apply integral_congr_ae
          filter_upwards [hp.greedyLaw_starts_ae (0:Space d)] with Y hY
          simp [hY]
        _ = 0 := by simp
    simp [zero]
  · have root := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have hi := (div_le_iff₀ root).mp (interval _ (coef m hm stop)).2
    have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2
    change (β m)^2 ≤ _ at sq
    dsimp only [β] at sq
    rw [Real.sq_sqrt (div_nonneg (pos _) (Nat.cast_nonneg m)),mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)] at sq
    have := (div_le_iff₀ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))).mp sq
    linarith only [this]

end Capacity.Paper62
