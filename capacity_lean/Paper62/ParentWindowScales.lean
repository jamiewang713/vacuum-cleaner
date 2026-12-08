import Paper62.HeavyBallMonitorScales

/-! The rounded child radius, window length and earlier induction index of Section 7. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem parent_window_scales {α a : ℝ} (hp : 0<α) (ap : 0≤a) (A : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let γ := 1/(10*((d:ℝ)+a+1))
      let ε := γ/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let L := ⌈(R:ℝ)^ε⌉₊
      (d:ℝ)^2≤r ∧ 1000*(r:ℝ)≤R ∧ 4*(r:ℝ)*L+3*r<R/d ∧ Real.exp (2*A*d)≤r ∧
      100*r^2<T ∧ ⌊Real.sqrt (100*r^2:ℕ)/10⌋₊=r := by
  filter_upwards [heavy_ball_monitor_scales hp ap (2*|A|),eventually_ge_atTop 100] with d scales hd
  intro T beyond R γ ε δ r L
  have dr : (100:ℝ)≤d := by exact_mod_cast hd
  have dp : (0:ℝ)<d := by linarith only [dr]
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  obtain ⟨r2,ratio,range⟩ := scales T beyond
  change 2≤(r:ℝ) at r2
  change 1000*(r:ℝ)≤R at ratio
  have rr : (r:ℝ)≤R := by linarith only [r2,ratio]
  have rp : 0<(r:ℝ) := by linarith only [r2]
  have R1 : (1:ℝ)≤R := by linarith only [r2,ratio]
  have Rp := zero_lt_one.trans_le R1
  obtain ⟨high,low,_⟩ := range r le_rfl rr
  have rbig : (d:ℝ)^8≤r := high.trans (by linarith only [Real.log_le_sub_one_of_pos rp])
  have dd : (d:ℝ)^2≤r := (pow_le_pow_right₀ d1 (by decide : 2≤8)).trans rbig
  have g1 : γ≤1 := by dsimp only [γ]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [dp,ap]
  have e1 : ε≤1/4 := by dsimp only [ε]; linarith only [g1]
  have de : δ≤1/4 := by dsimp only [δ]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [e1,dp]
  let p := (R:ℝ)^(1/4:ℝ)
  have p1 : 1≤p := Real.one_le_rpow R1 (by norm_num)
  have bound (c : ℝ) (small : c≤1/4) : (⌈(R:ℝ)^c⌉₊:ℝ)≤2*p := by
    have le := Real.rpow_le_rpow_of_exponent_le R1 small
    change (R:ℝ)^c≤p at le
    linarith only [Nat.ceil_lt_add_one (Real.rpow_nonneg Rp.le c),le,p1]
  have rcap := bound δ de
  have Lcap := bound ε e1
  have p2 : p^2=Real.sqrt (R:ℝ) := by
    dsimp only [p]; rw [← Real.rpow_mul_natCast Rp.le,Real.sqrt_eq_rpow]; norm_num
  have root : 24*(d:ℝ)<Real.sqrt R := (Real.lt_sqrt (by positivity)).mpr (by nlinarith only [dd,ratio,dp])
  have cost : 4*(r:ℝ)*L+3*r≤22*Real.sqrt R := by
    rw [← p2]
    change (r:ℝ)≤2*p at rcap
    change (L:ℝ)≤2*p at Lcap
    nlinarith only [mul_le_mul rcap Lcap (Nat.cast_nonneg L) (by linarith only [p1] : 0≤2*p),
      rcap,mul_le_mul_of_nonneg_right p1 (by linarith only [p1] : 0≤p)]
  have Tlow : (R:ℝ)≤Real.sqrt T/10 := Nat.floor_le (by positivity)
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg R) Tlow 2
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg T)] at sq
  refine ⟨dd,ratio,?_,(Real.le_log_iff_exp_le rp).mp ?_,?_,?_⟩
  · apply (lt_div_iff₀ dp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right cost dp.le,mul_lt_mul_of_pos_right root (Real.sqrt_pos.mpr Rp),
      Real.sq_sqrt Rp.le,mul_pos dp (Real.sqrt_pos.mpr Rp)]
  · nlinarith only [low,mul_le_mul_of_nonneg_right (le_abs_self A) dp.le,
      mul_le_mul_of_nonneg_left (le_self_pow₀ d1 (by decide : 4≠0)) (abs_nonneg A)]
  · exact_mod_cast (show 100*(r:ℝ)^2<T by nlinarith only [sq,pow_le_pow_left₀ (by positivity : 0≤1000*(r:ℝ)) ratio 2,sq_pos_of_pos rp])
  · push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤100),Real.sqrt_sq (Nat.cast_nonneg _),show Real.sqrt 100=10 by norm_num]
    simp

end Capacity.Paper62
