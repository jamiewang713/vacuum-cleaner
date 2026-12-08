import Paper62.ParentWindowScales

/-! The two mesh-color counts and the core occupancies fit into the
parent quota surplus, uniformly over all parent indices. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem exceptional_visit_scales {α a : ℝ} (ap : 0≤a) (hp : 0<α) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let L := ⌈(r:ℝ)^ε⌉₊
      let N := ⌈(R:ℝ)^ε⌉₊
      let k := ⌈20*(δ⁻¹)^2*Real.log R⌉₊
      let c := ⌈800*Real.sqrt d⌉₊
      let s := ⌈100*Real.sqrt d*(Real.log R)^2⌉₊
      10≤L ∧ ((c^d+s^d)*k*(2*r^d+1)+L+1)*(L+1)≤N := by
  filter_upwards [heavy_ball_monitor_scales hp ap 20,eventually_ge_atTop 100000,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (a+1)] with d sizes hd ha
  intro T beyond R ε δ r L N k c s
  have dr : (100000:ℝ)≤d := by exact_mod_cast hd
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have dp := zero_lt_one.trans_le d1
  have ep : 0<ε := by dsimp only [ε]; positivity
  have de : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨two,ratio,all⟩ := sizes T beyond
  change 2≤(r:ℝ) at two
  change 1000*(r:ℝ)≤R at ratio
  have r1 : (1:ℝ)≤r := by linarith only [two]
  have R1 : (1:ℝ)≤R := by linarith only [two,ratio]
  have rp := zero_lt_one.trans_le r1
  have Rp := zero_lt_one.trans_le R1
  let B := Real.log R
  let S := Real.log r
  have rr : (r:ℝ)≤R := by linarith only [two,ratio]
  obtain ⟨high,big,logs⟩ := all r le_rfl rr
  change (d:ℝ)^8≤S at high
  change 100*Real.log B≤S at logs
  have dB : (d:ℝ)≤B := (le_self_pow₀ d1 (by decide : 8≠0)).trans ((all R rr le_rfl).1)
  have Bp := dp.trans_le dB
  have B1 := d1.trans dB
  have rbig : 1000≤r := by
    exact_mod_cast (show (1000:ℝ)≤r by linarith only [dr,(le_self_pow₀ d1 (by decide : 8≠0)).trans high,Real.log_le_sub_one_of_pos rp])
  have eight : B^8≤r := by
    have test : Real.exp (8*Real.log B)≤r := (Real.le_log_iff_exp_le rp).mp (by linarith only [logs,Real.log_nonneg B1])
    change Real.exp ((8:ℕ)*Real.log B)≤r at test
    rwa [Real.exp_nat_mul,Real.exp_log Bp] at test
  have root : Real.sqrt (d:ℝ)≤B := ((Real.sqrt_le_left dp.le).mpr (le_self_pow₀ d1 (by decide : 2≠0))).trans dB
  have ei : ε⁻¹=1000*((d:ℝ)+a+1) := by dsimp only [ε]; field_simp; norm_num
  have di : δ⁻¹≤(d:ℝ)^3 := by
    have id : δ⁻¹=10000*((d:ℝ)+a+1)*(d+1) := by dsimp only [δ,ε]; field_simp; ring
    rw [id]
    have mul := mul_le_mul (show (d:ℝ)+a+1≤2*d by linarith only [ha])
      (show (d:ℝ)+1≤2*d by linarith only [d1]) (by positivity) (by positivity)
    nlinarith only [mul,mul_le_mul_of_nonneg_right dr (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  have ksmall : k≤r := Nat.ceil_le.mpr (by
    have pow := pow_le_pow_left₀ (inv_nonneg.mpr de.le) (di.trans (pow_le_pow_left₀ dp.le dB 3)) 2
    nlinarith only [mul_le_mul_of_nonneg_right pow Bp.le,eight,
      mul_le_mul_of_nonneg_right (show 20≤B by linarith only [dr,dB]) (pow_nonneg Bp.le 7)])
  have cs : c≤r := Nat.ceil_le.mpr (by
    nlinarith only [root,dr,dB,eight,pow_le_pow_right₀ B1 (by decide : 2≤8),
    mul_le_mul_of_nonneg_right (show 800≤B by linarith only [dr,dB]) Bp.le])
  have ss : s≤r := Nat.ceil_le.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right root (sq_nonneg B),
    mul_le_mul_of_nonneg_right (show 100≤B by linarith only [dr,dB]) (pow_nonneg Bp.le 3),eight,pow_le_pow_right₀ B1 (by decide : 4≤8)])
  have e1 : ε≤1 := by dsimp only [ε]; rw [div_div]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [ap,dp]
  have lsmall : L≤r := Nat.ceil_le.mpr (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le r1 e1)
  have long : 10≤L := by
    have pay : 10*ε⁻¹≤S := by
      rw [ei]
      nlinarith only [ha,high,pow_le_pow_right₀ d1 (by decide : 2≤8),mul_le_mul_of_nonneg_right dr dp.le]
    have val := mul_le_mul_of_nonneg_right pay ep.le
    rw [mul_assoc,inv_mul_cancel₀ ep.ne',mul_one] at val
    have enough : (10:ℝ)≤(r:ℝ)^ε := by rw [Real.rpow_def_of_pos rp]; linarith only [val,Real.add_one_le_exp (Real.log r*ε)]
    exact_mod_cast enough.trans (Nat.le_ceil _)
  have paid : r^(2*d+3)≤N := by
    let x := (R:ℝ)^δ
    have xpos : 0<x := Real.rpow_pos_of_pos Rp δ
    have round := Nat.ceil_lt_add_one xpos.le
    change (r:ℝ)<x+1 at round
    have x2 : (r:ℝ)≤x^2 := by nlinarith only [round,show (1000:ℝ)≤r by exact_mod_cast rbig,sq_nonneg (x-2)]
    have pow := pow_le_pow_left₀ rp.le x2 (2*d+3)
    rw [← pow_mul] at pow
    have id : ε=δ*(10*(d+1)) := by dsimp only [δ]; field_simp
    have res : x^(2*(2*d+3))≤(R:ℝ)^ε := by
      dsimp only [x]
      rw [← Real.rpow_mul_natCast Rp.le]
      apply Real.rpow_le_rpow_of_exponent_le R1
      rw [id]; push_cast; nlinarith only [de.le,mul_nonneg de.le dp.le]
    exact_mod_cast (pow.trans res).trans (Nat.le_ceil _)
  refine ⟨long,le_trans ?_ paid⟩
  have rn : 0<r := by omega
  have dn : 1≤r^d := pow_pos rn d
  have cost : (c^d+s^d)*k*(2*r^d+1)≤6*r^(2*d+1) := by
    calc
      _ ≤ (r^d+r^d)*r*(3*r^d) := by gcongr <;> omega
      _ = _ := by rw [show 2*d+1=d+d+1 by omega,pow_succ,pow_add]; ring
  have rpay : r≤r^(2*d+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have left : (c^d+s^d)*k*(2*r^d+1)+L+1≤8*r^(2*d+1) := by omega
  calc
    _ ≤ (8*r^(2*d+1))*(2*r) := Nat.mul_le_mul left (by omega)
    _ = 16*r^(2*d+2) := by rw [show 2*d+2=(2*d+1)+1 by omega,pow_succ]; ring
    _ ≤ r^(2*d+3) := by rw [show 2*d+3=(2*d+2)+1 by omega,pow_succ]; rw [Nat.mul_comm 16]; exact Nat.mul_le_mul_left _ (by omega)

end Capacity.Paper62

