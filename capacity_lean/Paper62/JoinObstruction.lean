import Paper62.IntervalJoin
import Paper62.SparseOccupation
import Capacity.FirstJumpLawDensity928
import Capacity.SparseSetAvoidance928

/-! Why a dimension-free tail at the unscaled power threshold cannot hold
on every horizon. At the first cut, opposite first jumps force a discrepancy
of order the unit-volume radius with probability at least exp(-10d). -/
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {cfg : Ω → Configuration d}

private theorem first_step_patch (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (s : ℕ) (x : Space d) (hx : ‖x‖ = unitVolumeRadius d/2) :
    ENNReal.ofReal (Real.exp (-5*(d:ℝ))) ≤
      (Measure.infinitePi (fun _ : ℕ => μ))
        (intervalEndpoint cfg s 1 ⁻¹' ball x ((1/16)*unitVolumeRadius d)) := by
  let a := unitVolumeRadius d
  let U := ball x ((1/16)*a)
  have ha : 0 < a := unitVolumeRadius_pos d
  have mU : MeasurableSet U := measurableSet_ball
  have md : MeasurableSet {v : Path d | v 1 ∈ U} := mU.preimage (measurable_pi_apply 1)
  change _ ≤ (Measure.infinitePi (fun _ : ℕ => μ)) (intervalPath cfg s ⁻¹' {v : Path d | v 1 ∈ U})
  rw [← Measure.map_apply (measurable_intervalPath hc s) md,intervalPath_law hp hc hd,
    poissonGreedyLaw,Measure.map_apply (measurable_greedyPath hc measurable_const) md]
  change _ ≤ μ ((fun w => greedyPath (cfg w).1 0 1) ⁻¹' U)
  rw [← Measure.map_apply (measurable_greedyPath_eval hc measurable_const 1) mU]
  change _ ≤ poissonFirstJumpLaw μ cfg U
  rw [hp.firstJumpLaw_eq_withDensity928 hd,withDensity_apply _ mU]
  have vol : volume U = ENNReal.ofReal ((1/16:ℝ)^d) := by
    dsimp only [U,a]
    rw [Measure.addHaar_ball_mul_of_pos volume _ (by norm_num : (0:ℝ)<1/16),
      finrank_euclideanSpace_fin,volume_ball_unitVolumeRadius hd,mul_one]
  have price : Real.exp (-5*(d:ℝ)) ≤ Real.exp (-1)*((1/16:ℝ)^d) := by
    have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have exp : Real.exp (-4) ≤ (1/16:ℝ) := by
      rw [Real.exp_neg,one_div]
      apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<16)).mpr
      have log16 : Real.log (16:ℝ) ≤ 4 := by
        rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
        norm_num
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      exact (Real.log_le_iff_le_exp (by norm_num)).mp log16
    calc
      _ ≤ Real.exp (-1 + (d:ℝ)*(-4)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by rw [Real.exp_add,Real.exp_nat_mul]; gcongr
  apply (ENNReal.ofReal_le_ofReal price).trans
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,← vol,← setLIntegral_const]
  apply setLIntegral_mono' mU
  intro y hy
  have hdist := mem_ball.mp hy
  rw [dist_eq_norm] at hdist
  have yn : ‖y‖ ≤ a := by
    change ‖x‖ = a/2 at hx
    linarith [norm_sub_norm_le y x]
  have one : unitBallCoefficient d*a^d = 1 := by
    rw [show a=unitVolumeRadius d from rfl, unitVolumeRadius_pow hd,mul_inv_cancel₀ (unitBallCoefficient_pos d).ne']
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) yn _) (unitBallCoefficient_pos d).le).trans_eq one

private theorem second_endpoint_outside (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d) :
    ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ), ‖intervalEndpoint cfg 0 1 w‖ ≤ ‖intervalEndpoint cfg 0 2 w‖ := by
  have h : ∀ᵐ v ∂poissonGreedyLaw μ cfg 0, ‖v 1‖ ≤ ‖v 2‖ := by
    apply (ae_map_iff (hp.greedyPath_aemeasurable 0)
      (measurableSet_le (measurable_pi_apply 1).norm (measurable_pi_apply 2).norm)).mpr
    filter_upwards [hp.ae_infinite hd] with w hi
    apply le_of_not_gt
    intro bad
    apply next_point_not_mem_sweptHistory (cfg w).2 hi 0 1
    rw [show (1:ℕ)=0+1 by rfl,sweptHistory_succ]
    right; right
    simpa only [stepBall,greedyPath_zero,zero_add,mem_ball,dist_zero_right,dist_zero_left] using bad
  exact (show MeasurePreserving (intervalPath cfg 0) (Measure.infinitePi (fun _ : ℕ => μ))
    (poissonGreedyLaw μ cfg 0) from ⟨measurable_intervalPath hc 0,intervalPath_law hp hc hd 0⟩).quasiMeasurePreserving.ae h

/-- This lower bound concerns the same shared proposal stream as the join estimate. -/
theorem first_cut_join_lower (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d) :
    ENNReal.ofReal (Real.exp (-10*(d:ℝ))) ≤
      (Measure.infinitePi (fun _ : ℕ => μ)) {w | unitVolumeRadius d/4 < ‖intervalJoin cfg 0 1 1 w‖} := by
  let a := unitVolumeRadius d
  have ha : 0 < a := unitVolumeRadius_pos d
  let x : Space d := EuclideanSpace.single (⟨0,hd⟩ : Fin d) (a/2)
  have hx : ‖x‖ = a/2 := by simp [x,Real.norm_of_nonneg (half_pos ha).le]
  let U := ball x ((1/16)*a)
  let V := ball (-x) ((1/16)*a)
  have ind := intervalEndpoint_indep (μ:=μ) (config:=cfg) hc 0 1 1 1 (by decide)
  have pair := ind.measure_inter_preimage_eq_mul U V measurableSet_ball measurableSet_ball
  rw [show -10*(d:ℝ)= -5*(d:ℝ)+ -5*(d:ℝ) by ring,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply (mul_le_mul' (first_step_patch hp hc hd 0 x hx)
    (first_step_patch hp hc hd 1 (-x) ((norm_neg _).trans hx))).trans
  rw [← pair]
  apply measure_mono_ae
  filter_upwards [second_endpoint_outside hp hc hd] with w outside
  rintro ⟨h₁,h₂⟩
  let u := intervalEndpoint cfg 0 1 w
  let v := intervalEndpoint cfg 1 1 w
  let z := intervalEndpoint cfg 0 2 w
  have ux : ‖u-x‖ < (1/16)*a := by simpa only [dist_eq_norm] using mem_ball.mp h₁
  have vx : ‖v-(-x)‖ < (1/16)*a := by simpa only [dist_eq_norm] using mem_ball.mp h₂
  have low : a/2 - (1/16)*a < ‖u‖ := by
    have b := norm_sub_norm_le x u
    rw [norm_sub_rev] at b
    linarith
  have high : ‖u+v‖ < a/8 := by
    have b := norm_add_le (u-x) (v-(-x))
    rw [show u-x+(v-(-x))=u+v by abel] at b
    linarith
  change ‖u‖ ≤ ‖z‖ at outside
  change a/4 < ‖z-u-v‖
  rw [← sub_add_eq_sub_sub]
  linarith [norm_sub_norm_le z (u+v)]

/-- At n=2^d and the cut u=1 the printed all-horizon power estimate fails
for every fixed positive pair of tail constants. This witness is in the base
range, even though the post-base power estimate is valid. -/
theorem all_horizon_power_join_obstruction.{u} {α c C : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      ∀ B : ℝ, 0 ≤ B →
      let n : ℕ := 2^d
      let ε := 1/(1000*((d:ℝ)+B+1))
      2 ≤ n ∧ n ≤ baseHorizon α d ∧
      ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) <
        (Measure.infinitePi (fun _ : ℕ => μ)) {w | ∃ j ≤ n-1, (n:ℝ)^(2*ε) < ‖intervalJoin cfg 0 1 j w‖} := by
  filter_upwards [eventually_ge_atTop 2500,eventually_ge_atTop ⌈C⌉₊,eventually_ge_atTop ⌈48/c⌉₊,
    eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr hα) (show (0:ℝ)<1 by norm_num) 1]
    with d hd big big' grow
  intro Ω _ μ _ cfg hp hm B hB n ε
  have dp : 0 < d := by omega
  have d0 : (2500:ℝ) ≤ d := by exact_mod_cast hd
  have dr : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have n2 : 2 ≤ n := by
    change (2:ℕ)^1 ≤ 2^d
    exact pow_le_pow_right₀ (by norm_num) dp
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have logn : Real.log n = (d:ℝ)*Real.log 2 := by
    dsimp only [n]; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have loghi : Real.log n ≤ d := by
    rw [logn]
    exact mul_le_of_le_one_right dr.le (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have loglo : (d:ℝ)/2 ≤ Real.log n := by
    rw [logn,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) dr.le
  have base : n ≤ baseHorizon α d := by
    rw [one_mul,pow_one,← Real.exp_nat_mul,mul_comm (d:ℝ) α] at grow
    have bound := (Real.log_le_iff_le_exp np).mp (loghi.trans grow)
    exact Nat.cast_le.mp (bound.trans (baseHorizon_spec α d).1.1.2.le)
  have small : (n:ℝ)^(2*ε) ≤ unitVolumeRadius d/4 := by
    have ad := unitVolumeRadius_ge_sqrt_div_five dp
    have root : 50 ≤ Real.sqrt (d:ℝ) := (Real.le_sqrt (by norm_num) dr.le).mpr (by linarith)
    rw [Real.rpow_def_of_pos np]
    apply le_trans _ (show (2:ℝ) ≤ unitVolumeRadius d/4 by linarith)
    apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp
    apply le_trans _ (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    dsimp only [ε]
    rw [mul_one_div,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have lower : C*Real.exp (-c*(Real.log n)^2) < Real.exp (-10*(d:ℝ)) := by
    have cdim : 48 ≤ c*d := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp ((Nat.le_ceil (48/c)).trans (Nat.cast_le.mpr big'))
    have cC : C ≤ d := (Nat.le_ceil C).trans (Nat.cast_le.mpr big)
    have power : 12*(d:ℝ) ≤ c*(Real.log n)^2 := by
      have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) loglo 2) hc.le
      nlinarith only [sq,mul_le_mul_of_nonneg_right cdim dr.le]
    calc
      _ ≤ Real.exp d * Real.exp (-c*(Real.log n)^2) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (d:ℝ)]) (Real.exp_pos _).le
      _ < _ := by rw [← Real.exp_add]; exact Real.exp_lt_exp.mpr (by linarith)
  refine ⟨n2,base,?_⟩
  apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr lower)
  apply (first_cut_join_lower hp hm dp).trans
  exact measure_mono (fun w hit => ⟨1,by omega,small.trans_lt hit⟩)

end Capacity.Paper62
