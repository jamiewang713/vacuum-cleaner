import Paper62.ExceptionalVisitScales

/-! Trial counts, parent spending capacity and the exponential price for
one fixed family of separated children in Proposition 7.1. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem spent_trial_scales {α a p : ℝ} (ap : 0≤a) (hp : 0<α) (pp : 0<p) (pu : p≤1) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let L := ⌈(r:ℝ)^ε⌉₊
      let k := ⌈20*(δ⁻¹)^2*Real.log R⌉₊
      let m := ⌈40*(r:ℝ)^2⌉₊
      let q := ⌈(R:ℝ)^2/(d:ℝ)^2⌉₊
      let J := ⌊(k:ℝ)*(Real.log r)^3/100⌋₊
      let K := ⌈(R:ℝ)^2*(Real.log R)^3⌉₊
      0<m ∧ 0<q ∧ 0<L ∧ 2≤Real.log R ∧
        J*(m+L)≤k*(⌈(r:ℝ)^2*(Real.log r)^3⌉₊-L) ∧
        ((K/q+1:ℕ):ℝ)-p*J/2≤ -(k:ℝ)*(Real.log r)^2 := by
  filter_upwards [heavy_ball_monitor_scales hp ap (10000/p),induction_log_scales hp,eventually_ge_atTop 25] with d size logs hd
  intro T beyond R ε δ r L k m q J K
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have dp : 0<(d:ℝ) := by linarith only [dr]
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have de : 0<δ := by dsimp only [δ,ε]; positivity
  obtain ⟨two,ratio,all⟩ := size T beyond
  change 2≤(r:ℝ) at two
  change 1000*(r:ℝ)≤R at ratio
  have r1 : 1≤(r:ℝ) := by linarith only [two]
  have R1 : 1≤(R:ℝ) := by linarith only [two,ratio]
  have rp := zero_lt_one.trans_le r1
  have Rp := zero_lt_one.trans_le R1
  let S := Real.log r
  let B := Real.log R
  obtain ⟨high,big,_⟩ := all r le_rfl (by linarith only [two,ratio])
  change 10000/p*(d:ℝ)^4≤S at big
  have S2 : 2≤S := by linarith only [dr,(le_self_pow₀ d1 (by decide : 8≠0)).trans high]
  have B2 : 2≤B := S2.trans (Real.log_le_log rp (by linarith only [ratio,two]))
  have Sp : 0<S := by linarith only [S2]
  have Bp : 0<B := by linarith only [B2]
  have kp : 0<k := Nat.ceil_pos.mpr (by positivity : 0<20*(δ⁻¹)^2*B)
  have mp : 0<m := Nat.ceil_pos.mpr (by positivity)
  have qp : 0<q := Nat.ceil_pos.mpr (by positivity)
  have lp : 0<L := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos rp ε)
  have e1 : ε≤1 := by dsimp only [ε]; rw [div_div]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [ap,dp]
  have lc : L≤r := Nat.ceil_le.mpr (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le r1 e1)
  have lr : (L:ℝ)≤(r:ℝ)^2 := (Nat.cast_le.mpr lc).trans (le_self_pow₀ r1 (by decide : 2≠0))
  let Kc := ⌈(r:ℝ)^2*S^3⌉₊
  have oneS : 1≤S^3 := one_le_pow₀ (by linarith only [S2])
  have Lk : L≤Kc := (Nat.cast_le (α:=ℝ)).mp (lr.trans ((le_mul_of_one_le_right (sq_nonneg (r:ℝ)) oneS).trans (show (r:ℝ)^2*S^3≤(Kc:ℝ) from Nat.le_ceil _)))
  have mc : (m:ℝ)+L≤42*(r:ℝ)^2 := by
    have rnd := Nat.ceil_lt_add_one (by positivity : 0≤40*(r:ℝ)^2)
    change (m:ℝ)<_ at rnd
    linarith only [rnd,lr,one_le_pow₀ r1 (n:=2)]
  have half : 2*(L:ℝ)≤(r:ℝ)^2*S^3 := by
    nlinarith only [lr,mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith only [S2] : 1≤S) (by decide : 3≠0)) (sq_nonneg (r:ℝ)),
      mul_le_mul_of_nonneg_left S2 (sq_nonneg (r:ℝ))]
  have Jtop : (J:ℝ)≤(k:ℝ)*S^3/100 := Nat.floor_le (by positivity)
  refine ⟨mp,qp,lp,B2,?_,?_⟩
  · change J*(m+L)≤k*(Kc-L)
    have lower : (r:ℝ)^2*S^3≤Kc := Nat.le_ceil _
    have enough : (r:ℝ)^2*S^3/2≤(Kc:ℝ)-L := by linarith only [lower,half]
    have bound := mul_le_mul Jtop mc (by positivity : 0≤(m:ℝ)+L) (by positivity : 0≤(k:ℝ)*S^3/100)
    have cost := mul_le_mul_of_nonneg_left enough (Nat.cast_nonneg (α:=ℝ) k)
    have final : (J:ℝ)*((m:ℝ)+L)≤(k:ℝ)*((Kc:ℝ)-L) := by
      nlinarith only [bound,cost,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (pow_nonneg Sp.le 3)) (sq_nonneg (r:ℝ))]
    rw [← Nat.cast_sub Lk] at final
    exact_mod_cast final
  · have klower : 20*B≤(k:ℝ)*δ^2 := by
      have v := mul_le_mul_of_nonneg_right (Nat.le_ceil (20*(δ⁻¹)^2*B)) (sq_nonneg δ)
      change 20*(δ⁻¹)^2*B*δ^2≤(k:ℝ)*δ^2 at v
      field_simp at v ⊢
      linarith only [v]
    have dl : δ*B≤S := ((logs T beyond).2 (γ:=1) zero_lt_one (δ:=δ) (s:=(r:ℝ)) le_rfl).1
    have price : 20*B^3≤(k:ℝ)*S^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right klower (sq_nonneg B),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg de.le Bp.le) dl 2) (Nat.cast_nonneg (α:=ℝ) k)]
    have upper : (K:ℝ)≤2*(R:ℝ)^2*B^3 := by
      have rnd := Nat.ceil_lt_add_one (by positivity : 0≤(R:ℝ)^2*B^3)
      change (K:ℝ)<_ at rnd
      linarith only [rnd,one_le_mul_of_one_le_of_one_le (one_le_pow₀ R1 (n:=2)) (one_le_pow₀ (by linarith only [B2] : 1≤B) (n:=3))]
    have qlow : (R:ℝ)^2≤(q:ℝ)*(d:ℝ)^2 := (div_le_iff₀ (sq_pos_of_pos dp)).mp (Nat.le_ceil _)
    have div : ((K/q:ℕ):ℝ)≤2*(d:ℝ)^2*B^3 := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos Rp)).mp
      have use := mul_le_mul_of_nonneg_left qlow (Nat.cast_nonneg (α:=ℝ) (K/q))
      have natural : ((K/q:ℕ):ℝ)*q≤K := by exact_mod_cast Nat.div_mul_le_self K q
      nlinarith only [use,mul_le_mul_of_nonneg_right (natural.trans upper) (sq_nonneg (d:ℝ))]
    have pay : 10000*(d:ℝ)^2≤p*S := by
      have v := (div_le_iff₀ pp).mp (show 10000*(d:ℝ)^4/p≤S by simpa [div_mul_eq_mul_div] using big)
      nlinarith only [v,pow_le_pow_right₀ d1 (by decide : 2≤4)]
    have floor : (k:ℝ)*S^3/100<(J:ℝ)+1 := Nat.lt_floor_add_one _
    have kp1 : 1≤(k:ℝ) := by exact_mod_cast kp
    have mass : 1≤(k:ℝ)*S^2 := one_le_mul_of_one_le_of_one_le kp1 (one_le_pow₀ (by linarith only [S2]))
    push_cast
    nlinarith only [div,mul_le_mul_of_nonneg_right floor.le pp.le,
      mul_le_mul_of_nonneg_left pay (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg S)),
      mul_le_mul_of_nonneg_left price (sq_nonneg (d:ℝ)),mass,pu,
      mul_le_mul_of_nonneg_right (one_le_pow₀ d1 (n:=2)) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg S))]

end Capacity.Paper62

