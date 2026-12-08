import Paper62.MonitorFamilyCost

/-! Summing the cubic logarithmic tail over the large monitor family. -/
noncomputable section
namespace Capacity.Paper62

theorem heavy_ball_monitor_union {d : ℕ} (hd : 1≤d) {R : ℝ} (rp : 0<R) (dim : 100*(d:ℝ)^2≤Real.log R) :
    (∀ s : ℝ, 1≤s → s≤R →
      (Real.exp (20*d*Real.log (2*d))*Real.log (2*s)+1)*Real.exp (-(10*(Real.log R)^3)) ≤
        Real.exp (-6*(Real.log R)^3)) ∧
    4*R^(2*d+1)*Real.exp (-6*(Real.log R)^3)≤Real.exp (-3*(Real.log R)^3) := by
  let L := Real.log R
  have d1 : (1:ℝ)≤d := by exact_mod_cast hd
  have dp := zero_lt_one.trans_le d1
  have large : 100≤L := by nlinarith only [dim,one_le_pow₀ d1 (n:=2)]
  have Lp : 0<L := by linarith only [large]
  have dL : (d:ℝ)≤L := by nlinarith only [dim,le_self_pow₀ d1 (by decide : 2≠0),d1]
  have expCost : Real.exp (20*d*Real.log (2*d))≤Real.exp L := by
    apply Real.exp_le_exp.mpr
    nlinarith only [dim,mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by positivity : 0<2*(d:ℝ))) dp.le,sq_nonneg (d:ℝ),dp]
  constructor
  · intro s s1 sr
    have sp := zero_lt_one.trans_le s1
    have ln : Real.log (2*s)≤Real.exp (2*L) := by
      rw [Real.log_mul (by norm_num) sp.ne']
      linarith only [Real.log_le_log sp sr,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Real.add_one_le_exp (2*L),large]
    have bound := mul_le_mul expCost ln (Real.log_nonneg (by linarith only [s1])) (Real.exp_pos _).le
    rw [← Real.exp_add,show L+2*L=3*L by ring] at bound
    have extra : Real.exp (3*L)+1≤Real.exp (4*L) := by
      rw [show 4*L=3*L+L by ring,Real.exp_add]
      nlinarith only [mul_le_mul_of_nonneg_left (show 2≤Real.exp L by linarith only [Real.add_one_le_exp L,large]) (Real.exp_pos (3*L)).le,
        Real.one_le_exp (show 0≤3*L by positivity)]
    apply (mul_le_mul_of_nonneg_right ((add_le_add_left bound 1).trans extra) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    change 4*L+ -(10*L^3)≤ -6*L^3
    nlinarith only [le_self_pow₀ (by linarith only [large] : 1≤L) (by decide : 3≠0)]
  · change 4*R^(2*d+1)*Real.exp (-6*L^3)≤Real.exp (-3*L^3)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_exp]
    push_cast
    change Real.log 4+(2*d+1)*L+ -6*L^3≤ -3*L^3
    nlinarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),mul_le_mul_of_nonneg_right dL Lp.le,
      mul_le_mul_of_nonneg_right large (sq_nonneg L),mul_le_mul_of_nonneg_right large Lp.le,large]

end Capacity.Paper62
