import Paper62.ChildBrownianAvoidanceScales

/-! The join and Brownian comparison at the Section 7 burn-in are earlier
than the parent index. The spatial error fits the inward clearance. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem child_trial_comparison_scales {α a C : ℝ} (hp : 0<α) (ap : 0≤a) (cp : 0<C) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let δ := ((1/(10*((d:ℝ)+a+1)))/100)/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let b := ⌊(r:ℝ)^(0.1:ℝ)⌋₊
      let m := ⌈40*(r:ℝ)^2⌉₊
      let H := 2*⌈(R:ℝ)^2/(d:ℝ)^2⌉₊
      2≤b ∧ b≤m ∧ b≤H/2 ∧ 2*H<T ∧ (d:ℝ)^(-6:ℝ)*Real.exp (α*d)≤Real.log b ∧
        (d:ℝ)≤Real.log b ∧ ∀ j≤H, C*(j:ℝ)^(0.48:ℝ)<R/d := by
  filter_upwards [heavy_ball_buffer_log_scale hp ap,parent_window_scales hp ap 0,entrance_log_scale hp 6 2,
    eventually_ge_atTop 100,tendsto_natCast_atTop_atTop.eventually_ge_atTop ((4*C+1)^25)] with d logscale scales high hd fixed
  intro T beyond R δ r b m H
  have dr : (100:ℝ)≤d := by exact_mod_cast hd
  have d1 : 1≤(d:ℝ) := by linarith only [dr]
  have dp := zero_lt_one.trans_le d1
  obtain ⟨dd,ratio,margin,_⟩ := scales T beyond
  change (d:ℝ)^2≤(r:ℝ) at dd
  change 1000*(r:ℝ)≤(R:ℝ) at ratio
  change 4*(r:ℝ)*↑⌈(R:ℝ)^(1/(10*((d:ℝ)+a+1))/100)⌉₊+3*r<(R:ℝ)/d at margin
  have r1 : 1≤(r:ℝ) := (one_le_pow₀ d1).trans dd
  have rp := zero_lt_one.trans_le r1
  have Rp : 0<(R:ℝ) := by linarith only [ratio,r1]
  let x := (R:ℝ)/d
  have rx : (r:ℝ)≤x := by
    linarith only [margin,rp,mul_nonneg (show 0≤4*(r:ℝ) by positivity)
      (Nat.cast_nonneg (α:=ℝ) ⌈(R:ℝ)^(1/(10*((d:ℝ)+a+1))/100)⌉₊)]
  have x1 := r1.trans rx
  have xp := zero_lt_one.trans_le x1
  let γ := 1/(10*((d:ℝ)+a+1))
  have same : γ/(100*(10*((d:ℝ)+1)))=δ := by dsimp only [γ,δ]; field_simp
  have loglow := logscale T beyond (r:ℝ) (by rw [same])
  let L := (d:ℝ)^(-6:ℝ)*Real.exp (α*d)
  have L1 : 1≤L := (one_le_pow₀ d1 (n:=2)).trans high
  have shift : (d:ℝ)^(-5:ℝ)*Real.exp (α*d)=L*d := by
    dsimp only [L]; rw [show -(5:ℝ)= -6+1 by norm_num,Real.rpow_add dp,Real.rpow_one]; ring
  rw [shift] at loglow
  have gp : γ≤0.1 := by dsimp only [γ]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [ap,dp]
  have comp := Real.log_le_log (Real.rpow_pos_of_pos rp γ) (Real.rpow_le_rpow_of_exponent_le r1 gp)
  have nb : 1≤b := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow r1 (by norm_num : (0:ℝ)≤0.1))
  have br : 1≤(b:ℝ) := by exact_mod_cast nb
  have floor := Nat.lt_floor_add_one ((r:ℝ)^(0.1:ℝ))
  change _<(b:ℝ)+1 at floor
  have loss := Real.log_le_log (Real.rpow_pos_of_pos rp (0.1:ℝ)) (show (r:ℝ)^(0.1:ℝ)≤2*(b:ℝ) by linarith only [floor,br])
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le br).ne'] at loss
  have logb : L≤Real.log b := by
    nlinarith only [loglow,comp,loss,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),mul_le_mul_of_nonneg_left dr (zero_le_one.trans L1),L1]
  have db : (d:ℝ)≤Real.log b := ((le_self_pow₀ d1 (by decide : 2≠0)).trans high).trans logb
  have two : 2≤b := by
    exact_mod_cast (show (2:ℝ)≤(b:ℝ) by linarith only [db,dr,Real.log_le_sub_one_of_pos (zero_lt_one.trans_le br)])
  have bs : (b:ℝ)≤(r:ℝ) := (Nat.floor_le (Real.rpow_nonneg rp.le _)).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le r1 (by norm_num : (0.1:ℝ)≤1))
  have Hform : H=2*⌈x^2⌉₊ := by simp only [H,x,div_pow]
  have low : x^2≤((H/2:ℕ):ℝ) := by rw [Hform,show 2*⌈x^2⌉₊/2=⌈x^2⌉₊ by omega]; exact Nat.le_ceil _
  have upper : (H:ℝ)≤4*x^2 := by
    rw [Hform]; push_cast; linarith only [Nat.ceil_lt_add_one (sq_nonneg x),one_le_pow₀ x1 (n:=2)]
  have bhalf := (Nat.cast_le (α:=ℝ)).mp (bs.trans (rx.trans ((le_self_pow₀ x1 (by decide : 2≠0)).trans low)))
  have bm : b≤m := by
    apply (Nat.cast_le (α:=ℝ)).mp (bs.trans ?_)
    exact (le_self_pow₀ r1 (by decide : 2≠0)).trans ((by nlinarith only [sq_nonneg (r:ℝ)] : (r:ℝ)^2≤40*(r:ℝ)^2).trans (Nat.le_ceil _))
  have lo : 10*(R:ℝ)≤Real.sqrt T := by
    have fl := Nat.floor_le (by positivity : 0≤Real.sqrt (T:ℝ)/10)
    change (R:ℝ)≤_ at fl; linarith only [fl]
  have sq := pow_le_pow_left₀ (by positivity : 0≤10*(R:ℝ)) lo 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at sq
  have toR : x≤(R:ℝ) := div_le_self Rp.le d1
  have earlier : 2*H<T := by
    exact_mod_cast (show 2*(H:ℝ)<(T:ℝ) by nlinarith only [sq,upper,pow_le_pow_left₀ xp.le toR 2,sq_pos_of_pos Rp])
  refine ⟨two,bm,bhalf,earlier,logb,db,?_⟩
  intro j hj
  have root : 4*C<x^(0.04:ℝ) := by
    have bound := Real.rpow_le_rpow (pow_nonneg (show 0≤4*C+1 by linarith only [cp]) 25)
      (fixed.trans (((le_self_pow₀ d1 (by decide : 2≠0)).trans dd).trans rx)) (by norm_num : (0:ℝ)≤0.04)
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0≤4*C+1),show ((25:ℕ):ℝ)*0.04=1 by norm_num,Real.rpow_one] at bound
    linarith only [bound]
  have env := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) j) ((Nat.cast_le.mpr hj).trans upper) (by norm_num : (0:ℝ)≤0.48)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (sq_nonneg x),← Real.rpow_natCast,← Real.rpow_mul xp.le,
    show ((2:ℕ):ℝ)*0.48=0.96 by norm_num] at env
  have four : (4:ℝ)^(0.48:ℝ)≤4 := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (by norm_num : (0.48:ℝ)≤1)
  have price := mul_lt_mul_of_pos_right root (Real.rpow_pos_of_pos xp (0.96:ℝ))
  rw [← Real.rpow_add xp,show (0.04:ℝ)+0.96=1 by norm_num,Real.rpow_one] at price
  exact (mul_le_mul_of_nonneg_left (env.trans (mul_le_mul_of_nonneg_right four (Real.rpow_nonneg xp.le _))) cp.le).trans_lt (by linarith only [price])

end Capacity.Paper62

