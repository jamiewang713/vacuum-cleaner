import Paper62.RoundedBlockComparison
import Paper62.BrownianEndpointSmallBall

/-! The free H1 induction step at the current index in Proposition 5.1. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

private theorem return_failure_budget {d n : ℕ} (hd : 300 ≤ d) (np : 0 < n) (big : 10^12 ≤ Real.log n) :
    ENNReal.ofReal (321*Real.exp (-(Real.log n)^2/32000))+
      ENNReal.ofReal (Real.exp (1/2)*(20*(n:ℝ)^(0.45:ℝ)/Real.sqrt n)^d) ≤ ENNReal.ofReal (((n:ℝ)^10)⁻¹) := by
  let x := Real.log n
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have xl : 10^12 ≤ x := big
  have xp : 0 ≤ x := by linarith
  have factor : 20*(n:ℝ)^(0.45:ℝ)/Real.sqrt n ≤ Real.exp (-0.04*x) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos npos (0.45:ℝ),Real.rpow_def_of_pos npos (1/2:ℝ),
      mul_div_assoc,← Real.exp_sub]
    change 20*Real.exp (x*0.45-x*(1/2)) ≤ _
    have h : 20 ≤ Real.exp (0.01*x) := by linarith only [Real.add_one_le_exp (0.01*x),xl]
    apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]; congr 1; ring
  have small := pow_le_pow_left₀ (by positivity) factor d
  rw [← Real.exp_nat_mul] at small
  have p : (20*(n:ℝ)^(0.45:ℝ)/Real.sqrt n)^d ≤ Real.exp (-12*x) := small.trans (Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right (show (300:ℝ) ≤ d by exact_mod_cast hd) xp]))
  have t : Real.exp (-x^2/32000) ≤ Real.exp (-12*x) := Real.exp_le_exp.mpr (by
    nlinarith only [mul_nonneg xp (show 0 ≤ x-384000 by linarith)])
  have front : Real.exp (1/2) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num : (1/2:ℝ)≤1)).trans (by linarith [Real.exp_one_lt_d9])
  have room : 324 ≤ Real.exp (2*x) := by linarith only [Real.add_one_le_exp (2*x),xl]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 324*Real.exp (-12*x) := by
      change 321*Real.exp (-x^2/32000)+_ ≤ _
      linarith only [t,mul_le_mul front p (by positivity) (by norm_num)]
    _ ≤ Real.exp (2*x)*Real.exp (-12*x) := mul_le_mul_of_nonneg_right room (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add,show 2*x+ -12*x= -(10*x) by ring,Real.exp_neg]
      congr 1
      simpa only [x,Nat.cast_ofNat,Real.exp_log npos] using Real.exp_nat_mul (Real.log n) 10

/-- Strictly earlier H1 instances and the core windows at earlier indices give
H1(n) for the ordinary Poisson greedy law, for every n above the base. -/
theorem induction_return.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      poissonGreedyLaw μ cfg 0 {Y | ‖Y n‖ ≤ (n:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((n:ℝ)^10)⁻¹) := by
  obtain ⟨H,hH,comparison⟩ := induction_rounded_block_comparison.{u}
  refine ⟨H,hH,?_⟩
  intro h₁ h₁p small α A B h hα sep hA hB hh gap
  filter_upwards [comparison h₁ h₁p small α A B h hα sep hA hB hh gap,
    free_window_log_size hα (10^9) (by positivity),eventually_ge_atTop 300] with d comparison size hd
  intro n hn Ω _ μ _ cfg hp hc ε prior windows
  let b : ℕ := 2^⌊(3/4)*(Real.log n/Real.log 2)⌋₊
  let V := ∫ Y, ‖Y b‖^2 ∂poissonGreedyLaw μ cfg 0
  let σ := Real.sqrt (V/b)/Real.sqrt d
  obtain ⟨range,M,hM,stream,br,coupled⟩ := comparison n hn hp hc prior windows 0
  have sig : 0.1 ≤ σ := range.1
  have σpos : 0 < σ := by linarith
  have np : 0 < n := (Nat.zero_le _).trans_lt hn
  have large : 10^12 ≤ Real.log n := by nlinarith only [size n hn,Nat.cast_nonneg (α:=ℝ) d]
  let R := (n:ℝ)^(0.45:ℝ)
  have rp : 0 < R := Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _
  have grow : (n:ℝ)^(1/4:ℝ) ≤ R := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast np) (by norm_num)
  let Y (w : (ℕ → Ω) × BrownianTrajectory d) := intervalPath cfg 0 w.1
  have law : HasLaw Y (poissonGreedyLaw μ cfg 0) M :=
    (show HasLaw (intervalPath cfg 0) (poissonGreedyLaw μ cfg 0) (Measure.infinitePi fun _ : ℕ => μ) from
      ⟨(measurable_intervalPath hc 0).aemeasurable,intervalPath_law hp hc (by omega) 0⟩).comp stream
  have mret : MeasurableSet {y : Path d | ‖y n‖ ≤ (n:ℝ)^(1/4:ℝ)} := measurableSet_le (measurable_pi_apply n).norm measurable_const
  rw [← law.map_eq,Measure.map_apply_of_aemeasurable law.aemeasurable mret]
  let fail := {w : (ℕ → Ω) × BrownianTrajectory d | ∃ j ≤ n, R < ‖intervalEndpoint cfg 0 j w.1-σ • w.2 j‖}
  let ball := {w : (ℕ → Ω) × BrownianTrajectory d | ‖w.2 n‖ ≤ 20*R}
  have gaussian : M ball ≤ ENNReal.ofReal (Real.exp (1/2)*(20*R/Real.sqrt n)^d) := by
    simpa only [NNReal.coe_natCast] using brownian_endpoint_small_ball br (s:=(n:ℝ≥0)) (Nat.cast_pos.mpr np) (r:=20*R) (by positivity)
  apply (measure_mono (t:=fail ∪ ball) ?_).trans ((measure_union_le ..).trans ((add_le_add coupled gaussian).trans (return_failure_budget hd np large)))
  intro w good
  by_cases bad : w ∈ fail
  · exact Or.inl bad
  right
  have inside : ‖intervalEndpoint cfg 0 n w.1‖ ≤ (n:ℝ)^(1/4:ℝ) := good
  have err : ‖intervalEndpoint cfg 0 n w.1-σ • w.2 n‖ ≤ R := le_of_not_gt fun h => bad ⟨n,le_rfl,h⟩
  have diff := norm_sub_norm_le (σ • w.2 n) (intervalEndpoint cfg 0 n w.1)
  rw [norm_sub_rev,norm_smul,Real.norm_of_nonneg σpos.le] at diff
  change ‖w.2 n‖ ≤ 20*R
  nlinarith only [diff,err,inside,grow,mul_le_mul_of_nonneg_right sig (norm_nonneg (w.2 n))]

end Capacity.Paper62
