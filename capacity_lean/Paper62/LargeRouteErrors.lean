import Paper62.SmallRouteScales

/-! The finite-comparison and late-hit errors are smaller than any fixed
large-monitor route cost, uniformly over the permitted test horizons. -/
noncomputable section
open Filter Topology
namespace Capacity.Paper62

theorem large_route_errors {h C : ℝ} (hh : 0 < h) (hc : 0 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ {T S : ℕ} {R : ℝ}, Real.exp (h*d) ≤ T → Real.exp (h*d) ≤ R →
      (S:ℝ) ≤ 8*R^2 → Real.exp (-(Real.log (2*T))^2/4) ≤ Real.exp (-C*d) ∧
      Real.exp (-(h/64)*(d:ℝ)^2) ≤ Real.exp (-C*d) ∧ S*Real.exp (-R/64) ≤ Real.exp (-C*d) := by
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hh
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/128)
    (by norm_num)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)))
  have dom := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 (Real.one_lt_exp_iff.mpr hh)).bound
    (show 0 < 1/(128*C) by positivity)
  filter_upwards [grow.eventually_ge_atTop (4*C/h),grow.eventually_ge_atTop (64*C),
    (Real.tendsto_exp_atTop.comp grow).eventually_ge_atTop L,dom] with d large large' threshold dom
  intro T S R ht hr hS
  change 4*C/h ≤ h*d at large
  change 64*C ≤ h*d at large'
  have loglo : h*d ≤ Real.log (2*T) := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos (h*d)])).mpr (by linarith [Real.exp_pos (h*d)])
  have linear : (d:ℝ) ≤ 1/(128*C)*Real.exp (h*d) := by
    rw [mul_comm h,Real.exp_nat_mul]
    simpa only [pow_one,Real.norm_of_nonneg (Nat.cast_nonneg d),Real.norm_of_nonneg (pow_nonneg (Real.exp_pos h).le d)] using dom
  have size : 128*C*d ≤ R := by
    rw [div_mul_eq_mul_div,one_mul] at linear
    linarith [(le_div_iff₀ (show 0<128*C by positivity)).mp linear]
  have tail := hL R (threshold.trans hr)
  change R^(2:ℝ)*Real.exp (-(1/128)*R) < 1/8 at tail
  rw [Real.rpow_two,show -(1/128:ℝ)*R = -R/128 by ring] at tail
  refine ⟨Real.exp_le_exp.mpr ?_,Real.exp_le_exp.mpr ?_,?_⟩
  · have sq := pow_le_pow_left₀ (show 0 ≤ h*d by positivity) loglo 2
    nlinarith only [sq,mul_le_mul_of_nonneg_right ((div_le_iff₀ hh).mp large) (Nat.cast_nonneg d)]
  · nlinarith only [mul_le_mul_of_nonneg_right large' (Nat.cast_nonneg d)]
  · have half : (S:ℝ)*Real.exp (-R/128) ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hS (Real.exp_pos (-R/128)).le]
    rw [show -R/64 = -R/128+ -R/128 by ring,Real.exp_add,← mul_assoc]
    exact ((mul_le_mul_of_nonneg_right half (Real.exp_pos _).le).trans_eq (one_mul _)).trans (Real.exp_le_exp.mpr (by linarith))

end Capacity.Paper62
