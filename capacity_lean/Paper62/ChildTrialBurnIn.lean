import Paper62.ParentWindowScales
import Paper62.MaximalMoment

/-! The gamma-clock confinement of the original fresh walk through the
rounded burn-in in the parent trial on page 24. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace Capacity.Paper62

theorem child_trial_burn_in {α a : ℝ} (hp : 0<α) (ap : 0≤a) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let δ := ((1/(10*((d:ℝ)+a+1)))/100)/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let b := ⌊(r:ℝ)^(0.1:ℝ)⌋₊
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg →
      ∀ w : Space d, poissonGreedyLaw μ cfg w {Y | ∃ j≤b, (r:ℝ)/10<dist (Y j) w}≤ENNReal.ofReal (Real.exp (-(b:ℝ))) := by
  filter_upwards [heavy_ball_monitor_scales hp ap 0,eventually_ge_atTop 100] with d sizes hd
  intro T beyond R δ r b Ω _ μ cfg poisson w
  obtain ⟨two,ratio,all⟩ := sizes T beyond
  change 2≤(r:ℝ) at two
  change 1000*(r:ℝ)≤(R:ℝ) at ratio
  have dr : (100:ℝ)≤d := by exact_mod_cast hd
  have d1 : 1≤(d:ℝ) := by linarith only [dr]
  have r1 : 1≤(r:ℝ) := by linarith only [two]
  have rp := zero_lt_one.trans_le r1
  have b1 : 1≤b := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow r1 (by norm_num : (0:ℝ)≤0.1))
  have br : 1≤(b:ℝ) := by exact_mod_cast b1
  obtain ⟨big,_,_⟩ := all r le_rfl (by linarith only [two,ratio])
  have base : (d:ℝ)^4≤(r:ℝ) := (pow_le_pow_right₀ d1 (by decide : 4≤8)).trans (big.trans (by linarith only [Real.log_le_sub_one_of_pos rp]))
  have root : 40*(d:ℝ)≤Real.sqrt r := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg (α:=ℝ) r)).mpr
    have small : 40*(d:ℝ)≤(d:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right dr (Nat.cast_nonneg (α:=ℝ) d)]
    exact (pow_le_pow_left₀ (by positivity) small 2).trans (by simpa only [← pow_mul] using base)
  have shift : (b:ℝ)^2≤Real.sqrt r := by
    have bound : (b:ℝ)≤(r:ℝ)^(0.1:ℝ) := Nat.floor_le (Real.rpow_nonneg rp.le _)
    apply (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) b) bound 2).trans
    rw [← Real.rpow_mul_natCast rp.le,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
  let u := unitVolumeRadius d
  have up : 0<u := unitVolumeRadius_pos d
  have ad : u≤(d:ℝ) := by
    have upper := normalized_ball_radius_upper (by omega : 0<d) up (volume_ball_unitVolumeRadius (by omega) 0)
    nlinarith only [upper,dr,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d),sq_nonneg (Real.sqrt d-1)]
  let L := u*(4*(b:ℝ))
  have lp : 0<L := by dsimp only [L]; positivity
  have room : (b:ℝ)*L≤(r:ℝ)/10 := by
    have h := mul_le_mul root shift (sq_nonneg (b:ℝ)) (Real.sqrt_nonneg (r:ℝ))
    rw [← pow_two,Real.sq_sqrt (Nat.cast_nonneg _)] at h
    dsimp only [L]; nlinarith only [h,mul_le_mul_of_nonneg_right ad (sq_nonneg (b:ℝ))]
  have initial : ∀ᵐ Y ∂poissonGreedyLaw μ cfg w, Y 0=w := by
    apply (ae_map_iff (poisson.greedyPath_aemeasurable w) (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mpr
    exact ae_of_all _ (fun _ => rfl)
  apply (measure_mono_ae (t:=Draft928.rangeEvent b L) ?_).trans
  · have raw := Draft928.UnitPoissonCountLaw.poisson_range_bound poisson.completion
      poisson.configuration_measurable_completion (by omega : 0<d) w b lp
    rw [poisson.poissonGreedyLaw_completion] at raw
    apply raw.trans (ENNReal.ofReal_le_ofReal ?_)
    have vol : unitBallCoefficient d*L^d=(4*(b:ℝ))^d := by
      dsimp only [L,u]; rw [mul_pow,← mul_assoc,unitVolumeRadius_pow (by omega),mul_inv_cancel₀ (unitBallCoefficient_pos d).ne',one_mul]
    have pow : (2:ℝ)^b=Real.exp ((b:ℝ)*Real.log 2) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [vol,pow,← Real.exp_add,Real.exp_le_exp]
    have pay := le_self_pow₀ (show 1≤4*(b:ℝ) by linarith only [br]) (show d≠0 by omega)
    nlinarith only [pay,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) b)]
  · filter_upwards [initial] with Y eq
    rintro ⟨j,hj,far⟩
    exact ⟨j,hj,by rw [eq]; exact room.trans_lt far⟩

end Capacity.Paper62

