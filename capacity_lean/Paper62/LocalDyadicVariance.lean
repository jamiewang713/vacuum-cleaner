import Paper62.InductionVariance
import Paper62.LocalJoinScales

/-! The dyadic variance estimate from a local starting scale, across the base. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Capacity.Paper62

theorem induction_local_dyadic_coefficient.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h K : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 → 0 < K →
      ∀ᶠ d : ℕ in atTop, ∀ T u : ℕ, 2 ≤ Real.log u → (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log u →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (∀ j ∈ Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      let β (m : ℕ) := Real.sqrt ((∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0)/m)
      ∀ l : ℕ, 2^l*u ≤ T → |β u-β (2^l*u)| ≤ 16*(u:ℝ)^(2*ε-1/2) := by
  obtain ⟨H,hH,anchor⟩ := ordinary_join_Lp_through_base.{u}
  refine ⟨H,hH,?_⟩
  intro h₁ h₁p small α A B h K hα sep hA hB hh gap hK
  filter_upwards [anchor h₁ h₁p small α hα sep,induction_join_estimates.{u} hα hA hB hh gap,
    local_base_join_scale hα hK hB,eventually_ge_atTop 1] with d finite joins scale hd
  intro T u logu high Ω _ μ _ cfg hp hc ε prior windows β
  let V (i : ℕ) := ∫ Y, ‖Y i‖^2 ∂poissonGreedyLaw μ cfg 0
  have up : 0 < u := by
    rcases Nat.eq_zero_or_pos u with z | p
    · norm_num [z] at logu
    · exact p
  have amax : 2*ε ≤ 1/4 := by
    dsimp only [ε]; rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  have joined (p q : ℕ) (um : u < p+q) (stop : p+q ≤ T) :
      |Real.sqrt (V (p+q))-Real.sqrt (V p+V q)| ≤ 2*((p+q:ℕ):ℝ)^(2*ε) := by
    apply (ordinary_split_rms hp hc hd 0 p q).trans
    apply (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
    by_cases above : baseHorizon α d < p+q
    · have earlier (j : ℕ) (hj : j ∈ Finset.Ioc (d^100) (min q (p+q-1))) :=
        prior j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,by have := (Finset.mem_Ioc.mp hj).2; omega⟩)
      exact (joins 0 p q above hp hc earlier (windows (p+q) above stop)).2
    · have below := le_of_not_gt above
      have mp := up.trans um
      have lo := Real.log_le_log (Nat.cast_pos.mpr up) (Nat.cast_le.mpr um.le)
      have big : 2 ≤ Real.log (2*((p+q:ℕ):ℝ)) := (logu.trans lo).trans (Real.log_le_log (Nat.cast_pos.mpr mp) (by linarith [Nat.cast_nonneg (α:=ℝ) (p+q)]))
      have lp : 2 ≤ Real.log (4*(baseHorizon α d:ℝ)) := big.trans (Real.log_le_log (by positivity) (by
        linarith only [show ((p+q:ℕ):ℝ) ≤ baseHorizon α d from Nat.cast_le.mpr below,Nat.cast_nonneg (α:=ℝ) (p+q)]))
      have m := finite hp hc 0 p q below 2 (by norm_num) (by nlinarith only [lp,sq_nonneg (Real.log (4*(baseHorizon α d:ℝ))-1)])
      norm_num only [ENNReal.ofReal_ofNat] at m
      apply m.trans (ENNReal.ofReal_le_ofReal ?_)
      have pay := scale (p+q) (high.trans lo)
      change 26*unitVolumeRadius d*Real.log (2*((p+q:ℕ):ℝ))^2 ≤ ((p+q:ℕ):ℝ)^(2*ε) at pay
      have sq : 4 ≤ Real.log (2*((p+q:ℕ):ℝ))^2 := by nlinarith only [big,sq_nonneg (Real.log (2*((p+q:ℕ):ℝ))-2)]
      nlinarith only [pay,mul_le_mul_of_nonneg_left sq (unitVolumeRadius_pos d).le,(unitVolumeRadius_pos d).le]
  intro l stop
  have sum := dyadic_coefficient_variation V (fun _ => integral_nonneg fun _ => sq_nonneg _) up amax joined l stop
  have dist := dist_le_range_sum_dist (fun j : ℕ => β (2^j*u)) l
  simp only [Real.dist_eq,pow_zero,one_mul] at dist
  change (∑ j ∈ Finset.range l, |β (2^(j+1)*u)-β (2^j*u)|) ≤ _ at sum
  exact dist.trans ((Finset.sum_le_sum (fun j _ => (abs_sub_comm (β (2^j*u)) (β (2^(j+1)*u))).le)).trans sum)

end Capacity.Paper62
