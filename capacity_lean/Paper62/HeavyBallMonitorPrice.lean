import Paper62.HeavyBallMonitorScales

/-! Bounds on the mass and failure thresholds in the protected monitor test. -/
noncomputable section
open Filter
namespace Capacity.Paper62

/-- The displayed mass bound on p. 24 lies strictly below the large-family threshold.
The entrance exponent in (3.1) is the same one as in the seed probability. -/
theorem heavy_ball_monitor_price {d : ℕ} {s R G C a C₀ : ℝ}
    (hd : 2≤d) (s1 : 1<s) (sr : 1000*s≤R) (Gp : 0≤G) (Cp : 0≤C) (ap : 0≤a) (C0p : 0≤C₀)
    (pay : 100*(2000+G+C+C₀)*(d:ℝ)^4≤Real.log s)
    (loglog : 100*Real.log (Real.log R)≤Real.log s) :
    let γ := 1/(10*((d:ℝ)+a+1))
    let ℓ := s^γ
    let m := ⌈40*s^2/d⌉₊
    let H := 2*⌈R^2/d⌉₊
    let K := ⌈R^2*(Real.log R)^3⌉₊
    let u := 10*(Real.log R)^3
    let w := (512:ℝ)^d*s^2*ℓ^d/(Real.exp (-G*d)*(Real.exp (-C*(d:ℝ)^4)*ℓ^(-a)))
    let b := Real.exp (20*d*Real.log (2*d))*m*(1+(K:ℝ)/H+u)*Real.log (2*s)
    Real.exp 1*w*b+u<Real.exp (-C₀*d)*s^6 := by
  intro γ ℓ m H K u w b
  let S := Real.log s
  let L := Real.log R
  have d1 : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have dp := zero_lt_one.trans_le d1
  have sp := zero_lt_one.trans s1
  have rp : 0<R := by linarith only [sr,sp]
  have lp : 0<ℓ := Real.rpow_pos_of_pos sp _
  have gp : 0<γ := by dsimp only [γ]; positivity
  have d4 : 1≤(d:ℝ)^4 := one_le_pow₀ d1
  have dd4 : (d:ℝ)≤(d:ℝ)^4 := le_self_pow₀ d1 (by decide : 4≠0)
  have d24 : (d:ℝ)^2≤(d:ℝ)^4 := pow_le_pow_right₀ d1 (by decide : 2≤4)
  have cheap : 100*(d:ℝ)^4≤S := by
    nlinarith only [pay,mul_nonneg Gp (pow_nonneg dp.le 4),mul_nonneg Cp (pow_nonneg dp.le 4),mul_nonneg C0p (pow_nonneg dp.le 4),d4]
  have S1 : 1≤S := by linarith only [cheap,d4]
  have SL : S≤L := Real.log_le_log sp (by linarith only [sr,sp])
  have L1 := S1.trans SL
  have Lp := zero_lt_one.trans_le L1
  have Kbound : (K:ℝ)/H≤2*(d:ℝ)^2*L^3 := by
    apply monitor_spend_ratio (by omega) (by linarith only [cheap,dd4,SL,Real.log_le_sub_one_of_pos rp]) L1
    have h := (div_le_iff₀ (sq_pos_of_pos dp)).mpr (show R^2≤(R^2/d)*(d:ℝ)^2 by
      calc
        _ = (R^2/d)*d := (div_mul_cancel₀ _ dp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ d1 (by decide : 2≠0)) (by positivity))
    rw [div_pow]
    change R^2/(d:ℝ)^2≤((2*⌈R^2/d⌉₊:ℕ):ℝ)
    push_cast
    linarith only [h,Nat.le_ceil (R^2/d),Nat.cast_nonneg (α:=ℝ) ⌈R^2/d⌉₊]
  have mp : (0:ℝ)<m := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity : 0<40*s^2/d))
  have ms : (m:ℝ)≤41*s^2 := by
    have h := div_le_self (by positivity : 0≤40*s^2) d1
    nlinarith only [h,Nat.ceil_lt_add_one (by positivity : 0≤40*s^2/d),one_le_pow₀ s1.le (n:=2)]
  have lnM := Real.log_le_log mp ms
  rw [Real.log_mul (by norm_num) (sq_pos_of_pos sp).ne',Real.log_pow] at lnM
  have uPos : 0<u := by dsimp only [u]; positivity
  have countPos : 0<1+(K:ℝ)/H+u := by positivity
  have cnt : 1+(K:ℝ)/H+u ≤ 13*(d:ℝ)^2*L^3 := by
    change 1+(K:ℝ)/H+10*L^3 ≤ 13*(d:ℝ)^2*L^3
    nlinarith only [Kbound,mul_le_mul_of_nonneg_left (one_le_pow₀ L1 (n:=3)) (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_right (one_le_pow₀ d1 (n:=2)) (pow_nonneg Lp.le 3),one_le_pow₀ L1 (n:=3)]
  have lnCount := Real.log_le_log countPos cnt
  simp (disch := positivity) only [Real.log_mul,Real.log_pow] at lnCount
  have log2s : 0<Real.log (2*s) := Real.log_pos (by linarith only [s1])
  have ltest : Real.log (Real.log (2*s)) ≤ Real.log 2+Real.log L := by
    rw [← Real.log_mul (by norm_num) Lp.ne']
    apply Real.log_le_log log2s
    rw [Real.log_mul (by norm_num) sp.ne']
    linarith only [SL,L1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have exponent : ((d:ℝ)+a)*Real.log ℓ≤S/10 := by
    dsimp only [ℓ]; rw [Real.log_rpow sp]
    have coef : ((d:ℝ)+a)*γ≤1/10 := by
      dsimp only [γ]; rw [mul_one_div]; apply (div_le_iff₀ (by positivity)).mpr; linarith
    nlinarith only [mul_le_mul_of_nonneg_right coef (Real.log_nonneg s1.le)]
  have mesh : 20*d*Real.log (2*d)≤40*(d:ℝ)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by positivity : 0<2*(d:ℝ))) dp.le,d24,dp]
  have known : 1+512*(d:ℝ)+G*d+C*(d:ℝ)^4+41+13+2*(d:ℝ)+40*d^4+2+C₀*d+4≤S/2 := by
    nlinarith only [pay,d4,dd4,mul_le_mul_of_nonneg_left dd4 Gp,mul_le_mul_of_nonneg_left dd4 C0p,
      mul_nonneg Gp (pow_nonneg dp.le 4),mul_nonneg Cp (pow_nonneg dp.le 4),mul_nonneg C0p (pow_nonneg dp.le 4)]
  change 100*Real.log L≤S at loglog
  change Real.log m≤Real.log 41+2*S at lnM
  have target : 0<Real.exp (-C₀*d)*s^6/4 := by positivity
  have wPos : 0<w := by dsimp only [w]; positivity
  have bPos : 0<b := by dsimp only [b]; positivity
  have first : Real.exp 1*w*b≤Real.exp (-C₀*d)*s^6/4 := by
    apply (Real.log_le_log_iff (by positivity) target).mp
    dsimp only [w,b]
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_exp,Real.log_rpow lp]
    rw [← Real.log_mul (by norm_num : (2:ℝ)≠0) dp.ne',← Real.log_mul (by norm_num : (2:ℝ)≠0) sp.ne']
    change 1+(d*Real.log 512+2*S+d*Real.log ℓ-(-G*d+(-C*(d:ℝ)^4+-a*Real.log ℓ)))+
      (20*d*Real.log (2*d)+Real.log m+Real.log (1+(K:ℝ)/H+u)+Real.log (Real.log (2*s))) ≤ -C₀*d+6*S-Real.log 4
    nlinarith only [known,exponent,lnM,lnCount,ltest,mesh,loglog,S1,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<512)) dp.le,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<41),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),Real.log_le_sub_one_of_pos dp]
  have second : u≤Real.exp (-C₀*d)*s^6/4 := by
    apply (Real.log_le_log_iff uPos target).mp
    dsimp only [u]
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_exp]
    change Real.log 10+3*Real.log L ≤ -C₀*d+6*S-Real.log 4
    nlinarith only [known,loglog,S1,Gp,Cp,d4,d1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),mul_nonneg Gp dp.le,mul_nonneg Cp (pow_nonneg dp.le 4)]
  linarith only [first,second,target]

end Capacity.Paper62
