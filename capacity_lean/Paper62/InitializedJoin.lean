import Paper62.InductionJoinMoment

/-! Original-model joins when the entire required set of induction inputs lies in the base. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem initialized_join_estimates.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ h α B : ℝ, 0 < h → 6*h < Real.log 1.02 → 0 < α → 20*α < h₁ → 6*α < h/4 → 0 ≤ B →
      ∀ᶠ d : ℕ in atTop, ∀ (start a T : ℕ), let n := a+T
      baseHorizon α d < n → min T (n-1) ≤ baseHorizon α d → 100*⌊Real.sqrt n/30⌋₊^2 ≤ baseHorizon α d →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      let P := Measure.infinitePi (fun _ : ℕ => μ)
      P {ω | ∃ j ≤ T, (n:ℝ)^(2*ε) < ‖intervalJoin cfg start a j ω‖} ≤ 9*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) ∧
      eLpNorm (intervalJoin cfg start a T) 2 P ≤ ENNReal.ofReal (2*(n:ℝ)^(2*ε)) := by
  obtain ⟨A,H,hA,hH,baseCore⟩ := base_h2.{u,0}
  obtain ⟨H',hH',ordinary⟩ := ordinary_return_through_base.{u}
  refine ⟨min H H',lt_min hH hH',?_⟩
  intro h₁ hp₁ hu h α B hh gap hα ha₁ ha₂ hB
  have hupp : h ≤ 1/4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.02)]
  filter_upwards [baseCore h₁ hp₁ (hu.trans (min_le_left ..)) h α hh hupp hα ha₁ ha₂,
    ordinary h₁ hp₁ (hu.trans (min_le_right ..)) α hα ha₁,
    induction_join_estimates.{u} hα (zero_le_one.trans hA) hB hh gap,eventually_ge_atTop 80] with d core radial join hd
  intro start a T n hn earlier initialized Ω _ μ _ cfg hp hc ε P
  apply join start a T hn hp hc
  · intro j hj
    obtain ⟨low,high⟩ := Finset.mem_Ioc.mp hj
    have d1 : (80:ℝ) ≤ d := by exact_mod_cast hd
    have j1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have ad := unitVolumeRadius_ge_sqrt_div_five (by omega : 0 < d)
    have root : (5:ℝ) ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    have ball := radial hp j low.le (high.trans earlier) 0
    apply (measure_mono ?_).trans (ball.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro Y inside
      apply mem_closedBall.mpr
      rw [dist_zero_right]
      exact inside.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · have pow := Real.rpow_le_rpow_of_exponent_le j1 (show -(d:ℝ)/8 ≤ -(10:ℝ) by linarith)
      simpa only [Real.rpow_neg (Nat.cast_nonneg j),show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast] using pow
  · intro low _ o π ν _
    let b := ⌊Real.sqrt n/30⌋₊
    have sq : 100*(b:ℝ)^2 ≤ baseHorizon α d := by exact_mod_cast initialized
    have radius : 10*(b:ℝ) ≤ Real.sqrt (baseHorizon α d) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith only [sq])
    have cut := core o b low (by linarith : (b:ℝ) ≤ Real.sqrt (baseHorizon α d)/10) hp hc π ν B hB
    have same : 1/(10*((d:ℝ)+B+1))/100 = ε := by
      rw [div_div]
      apply congrArg (fun c : ℝ => 1/c)
      ring
    simpa only [same,failedCoreWindow,mem_ofPred_eq,b,n,ε] using cut

end Capacity.Paper62
