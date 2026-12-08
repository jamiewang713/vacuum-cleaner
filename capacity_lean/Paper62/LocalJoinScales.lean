import Paper62.RelaxedJoinScales

/-! The finite-base threshold at the deterministic prefix scales of Proposition 5.1. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem local_base_join_scale {α K B : ℝ} (hα : 0 < α) (_hK : 0 < K) (hB : 0 ≤ B) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log n →
      let ε := 1/(1000*((d:ℝ)+B+1))
      26*unitVolumeRadius d * (Real.log (2*(n:ℝ)))^2 ≤ (n:ℝ)^(2*ε) := by
  let c := 1000*(B+2)
  have cp : 0 < c := by dsimp [c]; positivity
  filter_upwards [eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr hα)
    (show 0 < 10000*c^3 by positivity) (⌈K⌉₊+4),eventually_ge_atTop 1] with d grow hd
  intro n above ε
  let x := Real.log n
  let q := 1000*((d:ℝ)+B+1)
  let v := x/q
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have q1 : 1 ≤ q := by dsimp [q]; linarith
  have qp : 0 < q := by linarith
  have qmax : q ≤ c*d := by dsimp [q,c]; nlinarith [mul_nonneg hB (sub_nonneg.mpr d1)]
  have high : (d:ℝ)^K ≤ (d:ℝ)^⌈K⌉₊ := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le d1 (Nat.le_ceil K)
  rw [Real.rpow_neg dp.le,inv_mul_eq_div] at above
  have comp := (div_le_iff₀ (Real.rpow_pos_of_pos dp K)).mp above
  change Real.exp (α*d) ≤ x*(d:ℝ)^K at comp
  have xp : 0 < x := pos_of_mul_pos_left ((Real.exp_pos _).trans_le comp) (Real.rpow_nonneg dp.le _)
  rw [← Real.exp_nat_mul,mul_comm (d:ℝ) α,pow_add] at grow
  have strip : 10000*c^3*(d:ℝ)^4 ≤ x := by
    apply le_of_mul_le_mul_right _ (pow_pos dp ⌈K⌉₊)
    calc
      _ = 10000*c^3*((d:ℝ)^⌈K⌉₊*d^4) := by ring
      _ ≤ _ := grow.trans (comp.trans (mul_le_mul_of_nonneg_left high xp.le))
  have big : 10000*q^2*d ≤ v := by
    apply (le_div_iff₀ qp).mpr
    have bound := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ qp.le qmax 3) dp.le
    rw [mul_pow] at bound
    nlinarith only [bound,strip]
  have v1 : 1 ≤ v := by
    have mul := one_le_mul_of_one_le_of_one_le (one_le_pow₀ q1 (n:=2)) d1
    linarith
  have eq : v*q=x := div_mul_cancel₀ _ qp.ne'
  have x1 : 1 ≤ x := by rw [← eq]; exact one_le_mul_of_one_le_of_one_le v1 q1
  have np : 0 < (n:ℝ) := by
    rcases Nat.eq_zero_or_pos n with z | p
    · norm_num [x,z] at xp
    · exact Nat.cast_pos.mpr p
  have rad := normalized_ball_radius_upper hd (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius hd 0)
  have ad : unitVolumeRadius d ≤ d := by
    nlinarith only [rad,Real.sq_sqrt dp.le,sq_nonneg (Real.sqrt d-1),d1]
  have logupper : Real.log (2*(n:ℝ)) ≤ 2*x := by
    rw [Real.log_mul (by norm_num) np.ne']
    change Real.log 2+x ≤ 2*x
    linarith only [x1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have logpos : 0 ≤ Real.log (2*(n:ℝ)) := by
    rw [Real.log_mul (by norm_num) np.ne']
    exact add_nonneg (Real.log_nonneg (by norm_num)) xp.le
  have term := mul_le_mul ad (pow_le_pow_left₀ logpos logupper 2) (sq_nonneg _) dp.le
  have exp := Real.pow_div_factorial_le_exp (2*v) (by linarith) 3
  norm_num at exp
  have vx : x^2 = v^2*q^2 := by rw [← eq,mul_pow]
  have room := mul_le_mul_of_nonneg_right big (sq_nonneg v)
  rw [Real.rpow_def_of_pos np,show Real.log n*(2*ε)=2*v by dsimp [ε,v,q,x]; field_simp]
  nlinarith only [term,room,exp,show (2*x)^2=4*(v^2*q^2) by rw [mul_pow,vx]; ring]

end Capacity.Paper62
