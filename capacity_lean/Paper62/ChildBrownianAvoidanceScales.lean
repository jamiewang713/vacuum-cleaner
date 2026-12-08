import Paper62.BadChildPrice

/-! The sum of the separated-child and expanding-ball Brownian return
probabilities tends to zero in dimension, uniformly over the parent horizon. -/
noncomputable section
open Filter
open scoped NNReal
namespace Capacity.Paper62

theorem child_brownian_avoidance_scales {α a C : ℝ} (hp : 0<α) (ap : 0≤a) (cp : 0<C) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let δ := ((1/(10*((d:ℝ)+a+1)))/100)/(10*((d:ℝ)+1))
      let B := Real.log R
      let r := ⌈(R:ℝ)^δ⌉₊
      let k := ⌈20*δ⁻¹^2*B⌉₊
      let b := ⌊(r:ℝ)^(0.1:ℝ)⌋₊
      let m := ⌈40*(r:ℝ)^2⌉₊
      let t := m-b
      0<(r:ℝ) ∧ 3≤B ∧ b≤t ∧ 36*(r:ℝ)^2≤(t:ℝ) ∧
      (1/2:ℝ)^(d-2)+(k:ℝ)*(8/B^2)^(d-2)+(k:ℝ)*2*(80*C*(t:ℝ)^(-(1/50):ℝ))^(d-2)
        ≤4*(1/2:ℝ)^(d-5) := by
  filter_upwards [heavy_ball_monitor_scales hp ap 0,eventually_ge_atTop 100000,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (a+1) (80*C))] with d sizes hd fixed
  intro T beyond R δ B r k b m t
  have dr : (100000:ℝ)≤d := by exact_mod_cast hd
  have d1 : 1≤(d:ℝ) := by linarith only [dr]
  have dp := zero_lt_one.trans_le d1
  have ha := (le_max_left (a+1) (80*C)).trans fixed
  have hC := (le_max_right (a+1) (80*C)).trans fixed
  have de : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨two,ratio,all⟩ := sizes T beyond
  change 2≤(r:ℝ) at two
  change 1000*(r:ℝ)≤(R:ℝ) at ratio
  have rp : 0<(r:ℝ) := by linarith only [two]
  have r1 : 1≤(r:ℝ) := by linarith only [two]
  have rr : (r:ℝ)≤R := by linarith only [two,ratio]
  obtain ⟨big,_,loglog⟩ := all r le_rfl rr
  have dB : (d:ℝ)^8≤B := big.trans (Real.log_le_log rp rr)
  have dsmall : (d:ℝ)≤B := (le_self_pow₀ d1 (by decide : 8≠0)).trans dB
  have B8 : 8≤B := by linarith only [dr,dsmall]
  have Bp : 0<B := by linarith only [B8]
  have B1 : 1≤B := by linarith only [B8]
  have inv : δ⁻¹≤(d:ℝ)^3 := by
    have id : δ⁻¹=10000*((d:ℝ)+a+1)*(d+1) := by dsimp only [δ]; field_simp; ring
    rw [id]
    have mul := mul_le_mul (show (d:ℝ)+a+1≤2*d by linarith only [ha])
      (show (d:ℝ)+1≤2*d by linarith only [d1]) (by positivity) (by positivity)
    nlinarith only [mul,mul_le_mul_of_nonneg_right dr (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  have inv2 : δ⁻¹^2≤(d:ℝ)^6 := by simpa only [← pow_mul] using pow_le_pow_left₀ (inv_nonneg.mpr de.le) inv 2
  have mult : 20*(d:ℝ)^6+1≤B := by
    have h := mul_le_mul_of_nonneg_right (show 21≤(d:ℝ)^2 by nlinarith only [d1,dr,le_self_pow₀ d1 (by decide : 2≠0)]) (pow_nonneg dp.le 6)
    nlinarith only [h,one_le_pow₀ d1 (n:=6),dB]
  have size : (k:ℝ)≤B^3 := by
    have ceil := Nat.ceil_lt_add_one (by positivity : 0≤20*δ⁻¹^2*B)
    change (k:ℝ)<_ at ceil
    have coef : 20*δ⁻¹^2+1≤B := by linarith only [inv2,mult]
    nlinarith only [ceil,mul_le_mul_of_nonneg_right coef Bp.le,B1,pow_le_pow_right₀ B1 (by decide : 2≤3)]
  have shift : (b:ℝ)≤(r:ℝ) := (Nat.floor_le (Real.rpow_nonneg rp.le _)).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le r1 (by norm_num : (0.1:ℝ)≤1))
  have ml : 40*(r:ℝ)^2≤(m:ℝ) := Nat.le_ceil _
  have rsq := le_self_pow₀ r1 (by decide : 2≠0)
  have bm : b≤m := by exact_mod_cast (show (b:ℝ)≤(m:ℝ) by linarith only [shift,rsq,ml,rp])
  have teq : (t:ℝ)=(m:ℝ)-b := Nat.cast_sub bm
  have bt : b≤t := by exact_mod_cast (show (b:ℝ)≤(t:ℝ) by linarith only [shift,rsq,ml,rp,teq])
  have time : 36*(r:ℝ)^2≤(t:ℝ) := by linarith only [shift,rsq,ml,rp,teq]
  have rt : (r:ℝ)≤(t:ℝ) := by linarith only [rsq,time,rp]
  have tp := rp.trans_le rt
  have grow : B^(100:ℝ)≤(t:ℝ) := by
    rw [Real.rpow_def_of_pos Bp]
    apply (Real.exp_le_exp.mpr (by linarith only [loglog] : Real.log B*100≤Real.log r)).trans
    rwa [Real.exp_log rp]
  have square : B^2≤(t:ℝ)^(1/50:ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg Bp.le _) grow (by norm_num : (0:ℝ)≤1/50)
    rwa [← Real.rpow_mul Bp.le,show (100:ℝ)*(1/50)=2 by norm_num,Real.rpow_two] at h
  have expanding : 80*C*(t:ℝ)^(-(1/50):ℝ)≤B⁻¹ := by
    rw [Real.rpow_neg tp.le,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (Real.rpow_pos_of_pos tp _) Bp]
    nlinarith only [square,mul_le_mul_of_nonneg_right (hC.trans dsmall) Bp.le]
  have remote : 8/B^2≤B⁻¹ := by rw [← one_div,div_le_div_iff₀ (sq_pos_of_pos Bp) Bp]; nlinarith only [mul_le_mul_of_nonneg_right B8 Bp.le]
  have common : (k:ℝ)*(B⁻¹)^(d-2)≤(1/2:ℝ)^(d-5) := by
    apply (mul_le_mul_of_nonneg_right size (by positivity)).trans
    rw [show d-2=3+(d-5) by omega,pow_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ Bp.ne',one_pow,one_mul]
    exact pow_le_pow_left₀ (inv_nonneg.mpr Bp.le) (by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (show 2≤B by linarith only [B8])) _
  have h₁ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) remote (d-2)) (Nat.cast_nonneg (α:=ℝ) k)).trans common
  have h₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) expanding (d-2)) (Nat.cast_nonneg (α:=ℝ) k)).trans common
  refine ⟨rp,by linarith only [B8],bt,time,?_⟩
  linarith only [h₁,h₂,pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (show d-5≤d-2 by omega)]

end Capacity.Paper62

