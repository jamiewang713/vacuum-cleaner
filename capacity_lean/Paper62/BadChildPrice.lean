import Paper62.ParentWindowScales

/-! The entropy of the child mesh versus the single-child H2 exponent.
The scale comparisons hold at every index beyond the induction base. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem child_mesh_exception_prices {α a : ℝ} (ap : 0≤a) (hp : 0<α) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let δ := ((1/(10*((d:ℝ)+a+1)))/100)/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let k := ⌈20*(δ⁻¹)^2*Real.log R⌉₊
      ∀ M : ℕ, (M:ℝ)≤(1+240*((R:ℝ)/r)*Real.sqrt d)^d →
        (M:ℝ)^k*(Real.exp (-(Real.log r)^2))^k≤Real.exp (-4*(Real.log R)^3) ∧
        (M:ℝ)*Real.exp (-((r:ℝ)^d)/4)≤Real.exp (-4*(Real.log R)^3) := by
  filter_upwards [heavy_ball_monitor_scales hp ap 10,induction_log_scales hp,eventually_ge_atTop 100000,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (a+1)] with d sizes logs hd ha
  intro T beyond R δ r k M hM
  have dr : (100000:ℝ)≤d := by exact_mod_cast hd
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have dp := zero_lt_one.trans_le d1
  have de : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨two,ratio,all⟩ := sizes T beyond
  change 2≤(r:ℝ) at two
  change 1000*(r:ℝ)≤R at ratio
  have rp : 0<(r:ℝ) := by linarith only [two]
  have Rp : 0<(R:ℝ) := by linarith only [ratio,two]
  let S := Real.log r
  let B := Real.log R
  obtain ⟨_,big,loglog⟩ := all r le_rfl (by linarith only [two,ratio])
  change 10*(d:ℝ)^4≤S at big
  have Sp : 0<S := (by positivity : 0<10*(d:ℝ)^4).trans_le big
  have Bp : 0<B := (by positivity : 0<Real.exp (α*d)/3).trans_le (logs T beyond).1
  have low : δ*B≤S := ((logs T beyond).2 (γ:=1) zero_lt_one (s:=(r:ℝ)) (δ:=δ) le_rfl).1
  have deltaInv : δ⁻¹≤(d:ℝ)^3 := by
    have id : δ⁻¹=10000*((d:ℝ)+a+1)*(d+1) := by dsimp only [δ]; field_simp; ring
    rw [id]
    have mul := mul_le_mul (show (d:ℝ)+a+1≤2*d by linarith only [ha])
      (show (d:ℝ)+1≤2*d by linarith only [d1]) (by positivity) (by positivity)
    nlinarith only [mul,mul_le_mul_of_nonneg_right dr (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  have Bupper : B≤(d:ℝ)^3*S := by
    have lo := mul_le_mul_of_nonneg_left low (inv_nonneg.mpr de.le)
    rw [← mul_assoc,inv_mul_cancel₀ de.ne',one_mul] at lo
    exact lo.trans (mul_le_mul_of_nonneg_right deltaInv Sp.le)
  have dR : (d:ℝ)≤R := by
    have le := Real.log_le_sub_one_of_pos rp
    change S≤(r:ℝ)-1 at le
    nlinarith only [le,big,ratio,le_self_pow₀ d1 (by decide : 4≠0),dp]
  have root := (Real.sqrt_le_left dp.le).mpr (by nlinarith only [d1,le_self_pow₀ d1 (by decide : 2≠0)] : (d:ℝ)≤(d:ℝ)^2)
  have rc : (R:ℝ)/r≤R := (div_le_iff₀ rp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left two Rp.le,Rp.le])
  have net : 1+240*((R:ℝ)/r)*Real.sqrt d≤(R:ℝ)^3 := by
    have Rbig : 1000≤(R:ℝ) := by linarith only [two,ratio]
    nlinarith only [mul_le_mul rc (root.trans dR) (Real.sqrt_nonneg _) Rp.le,
      mul_le_mul_of_nonneg_right Rbig (sq_nonneg (R:ℝ)),one_le_pow₀ (by linarith only [Rbig] : 1≤(R:ℝ)) (n:=2)]
  have entropy : (M:ℝ)≤Real.exp (S^2/2) := by
    apply hM.trans ((pow_le_pow_left₀ (by positivity) net d).trans ?_)
    rw [← Real.exp_log Rp,← Real.exp_nat_mul,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change (d:ℝ)*(3*B)≤S^2/2
    nlinarith only [mul_le_mul_of_nonneg_left Bupper dp.le,mul_le_mul_of_nonneg_right big Sp.le]
  have num : 20*B≤(k:ℝ)*δ^2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (20*(δ⁻¹)^2*B)) (sq_nonneg δ)
    change 20*(δ⁻¹)^2*B*δ^2≤(k:ℝ)*δ^2 at h
    field_simp at h ⊢
    linarith only [h]
  have cost : 20*B^3≤(k:ℝ)*S^2 := by
    have sq := pow_le_pow_left₀ (mul_nonneg de.le Bp.le) low 2
    nlinarith only [mul_le_mul_of_nonneg_right num (sq_nonneg B),mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α:=ℝ) k)]
  constructor
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M) entropy k) (by positivity)).trans
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    change (k:ℝ)*(S^2/2)+(k:ℝ)*(-S^2)≤ -4*B^3
    nlinarith only [cost,pow_nonneg Bp.le 3]
  · apply (mul_le_mul_of_nonneg_right entropy (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    have br : B≤r := (Real.log_le_log_iff Bp rp).mp (by
      change 100*Real.log B≤S at loglog
      change Real.log B≤S; linarith only [loglog,Sp])
    have sr : S≤r := (Real.log_le_sub_one_of_pos rp).trans (by linarith)
    have rbig : 24≤(r:ℝ) := by nlinarith only [sr,big,dr,le_self_pow₀ d1 (by decide : 4≠0)]
    have r1 : 1≤(r:ℝ) := by linarith only [two]
    nlinarith only [pow_le_pow_left₀ Sp.le sr 2,pow_le_pow_left₀ Bp.le br 3,
      pow_le_pow_right₀ r1 (by decide : 2≤3),pow_le_pow_right₀ r1 (by omega : 4≤d),
      mul_le_mul_of_nonneg_right rbig (pow_nonneg rp.le 3)]

end Capacity.Paper62

