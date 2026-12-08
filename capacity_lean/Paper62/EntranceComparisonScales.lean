import Paper62.RouteComparison

/-! Polynomial entrance scales in the finite comparison on page 21. -/
noncomputable section
open Filter
namespace Capacity.Paper62

/-- The finite comparison still fits the entrance tolerance at the initial polynomial depth,
where the exponential-in-dimension cutoff used for the earlier escape route is unavailable. -/
theorem entrance_finite_comparison_scale :
    ∀ᶠ d : ℕ in atTop, ∀ x : ℝ, (d:ℝ)^40 ≤ x →
      26*unitVolumeRadius d*Real.log (2*x)^2+
        3000000000000*unitVolumeRadius d*x^(1/3:ℝ)*Real.log (2*x)^6 ≤ x^(2/5:ℝ) := by
  let C : ℝ := 3000000000026*64
  have cp : 0<C := by norm_num [C]
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((isLittleO_log_rpow_rpow_atTop 6
    (by norm_num : (0:ℝ)<1/24)).bound (inv_pos.mpr cp))
  filter_upwards [radius_le_quarter,tendsto_natCast_atTop_atTop.eventually_ge_atTop (max X 4)] with d upper dim
  intro x lower
  change max X 4 ≤ (d:ℝ) at dim
  have d4 : (4:ℝ) ≤ d := (le_max_right ..).trans dim
  have d1 : (1:ℝ) ≤ d := by linarith
  have dx := (le_self_pow₀ d1 (by decide : 40≠0)).trans lower
  have xp : 0<x := by linarith only [dx,d4]
  have x1 : 1 ≤ x := d1.trans dx
  have radius : unitVolumeRadius d ≤ x^(1/40:ℝ) := by
    have dr : unitVolumeRadius d ≤ d := by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg d),sq_nonneg (Real.sqrt d-1),upper,d1]
    apply dr.trans
    have h := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg d) 40) lower (by norm_num : (0:ℝ) ≤ 1/40)
    rw [← Real.rpow_natCast (d:ℝ) 40,← Real.rpow_mul (Nat.cast_nonneg d)] at h
    norm_num at h
    exact h
  have l1 : 1 ≤ Real.log (2*x) := (Real.le_log_iff_exp_le (by positivity)).mpr (by
    linarith only [Real.exp_one_lt_d9,d4,dx])
  have l2 : Real.log (2*x) ≤ 2*Real.log x := by
    rw [Real.log_mul (by norm_num) xp.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith only [d4,dx] : 2≤x)]
  have h := hX x ((le_max_left ..).trans (dim.trans dx))
  change ‖(Real.log x)^(6:ℝ)‖ ≤ C⁻¹*‖x^(1/24:ℝ)‖ at h
  rw [show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg xp.le _)] at h
  have logbound : C*(Real.log x)^6 ≤ x^(1/24:ℝ) := by
    simpa only [← mul_assoc,mul_inv_cancel₀ cp.ne',one_mul] using mul_le_mul_of_nonneg_left h cp.le
  have powers : Real.log (2*x)^2 ≤ Real.log (2*x)^6 := pow_le_pow_right₀ l1 (by decide)
  have xpow := Real.one_le_rpow x1 (by norm_num : (0:ℝ) ≤ 1/3)
  have l6 : 3000000000026*Real.log (2*x)^6 ≤ x^(1/24:ℝ) := by
    have t := pow_le_pow_left₀ (zero_le_one.trans l1) l2 6
    dsimp only [C] at logbound
    nlinarith only [t,logbound]
  have rpos := (unitVolumeRadius_pos d).le
  calc
    _ ≤ 3000000000026*Real.log (2*x)^6*(unitVolumeRadius d*x^(1/3:ℝ)) := by
      have f := mul_le_mul_of_nonneg_left (powers.trans
        (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans l1) 6) xpow)) rpos
      linarith only [f]
    _ ≤ x^(1/24:ℝ)*(x^(1/40:ℝ)*x^(1/3:ℝ)) :=
      mul_le_mul l6 (mul_le_mul_of_nonneg_right radius (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add xp,← Real.rpow_add xp]; norm_num

end Capacity.Paper62

