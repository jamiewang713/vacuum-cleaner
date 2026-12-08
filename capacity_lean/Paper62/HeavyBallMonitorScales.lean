import Paper62.HeavyBallCutoffScale
import Paper62.MonitorSpendCost

/-! Numerical margins for the large monitor family of Proposition 6.3. -/
noncomputable section
open Filter
namespace Capacity.Paper62

/-- The full scale separation in (5.1) pays the dimension prefactors and the
logarithm of the parent radius at every monitored scale, with no upper time cutoff. -/
theorem heavy_ball_monitor_scales {α a : ℝ} (hp : 0<α) (ap : 0≤a) (D : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d<n →
      let R := ⌊Real.sqrt n/10⌋₊
      let γ := 1/(10*((d:ℝ)+a+1))
      let δ := (γ/100)/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      2≤(r:ℝ) ∧ 1000*(r:ℝ)≤R ∧ ∀ s : ℝ, (r:ℝ)≤s → s≤R →
        (d:ℝ)^8≤Real.log s ∧ D*(d:ℝ)^4≤Real.log s ∧ 100*Real.log (Real.log R)≤Real.log s := by
  filter_upwards [heavy_ball_buffer_log_scale hp ap,induction_log_scales hp,entrance_log_scale hp 5 8,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max D (a+1)),eventually_ge_atTop 1000000]
    with d cut scales grow fixed hd
  intro n beyond R γ δ r
  have dr : (1000000:ℝ)≤d := by exact_mod_cast hd
  have dp : (0:ℝ)<d := by linarith only [dr]
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have gp : 0<γ := by dsimp only [γ]; positivity
  have g1 : γ≤1 := by dsimp only [γ]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [dr,ap]
  have de : γ/(100*(10*((d:ℝ)+1)))=δ := by dsimp only [δ]; field_simp
  have L := (scales n beyond).1
  change Real.exp (α*d)/3≤Real.log R at L
  have rp : 0<(R:ℝ) := by
    by_contra! hn
    rw [le_antisymm hn (Nat.cast_nonneg _) ,Real.log_zero] at L
    linarith only [L,Real.exp_pos (α*d)]
  have r1 : (1:ℝ)≤R := by exact_mod_cast (Nat.cast_pos.mp rp)
  have delta : 0<δ := by dsimp only [δ]; positivity
  have deltaHalf : δ≤1/2 := by
    dsimp only [δ]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [g1,dp]
  have rmin : 1≤(r:ℝ) := (Real.one_le_rpow r1 delta.le).trans (Nat.le_ceil _)
  have huge (s : ℝ) (band : (r:ℝ)≤s) : (d:ℝ)^8≤Real.log s := by
    have bounds := (grow.trans (cut n beyond s (by rwa [de])))
    have ss := rmin.trans band
    have lp := Real.rpow_pos_of_pos (zero_lt_one.trans_le ss) γ
    exact bounds.trans (Real.log_le_log lp (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ss g1))
  have hmin := (huge r le_rfl).trans (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le rmin))
  have rlo : 2≤(r:ℝ) := by nlinarith only [hmin,dr,le_self_pow₀ d1 (by decide : 8≠0)]
  have rsmall : (r:ℝ)≤(R:ℝ)+1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg rp.le δ)).le.trans (by
    have v := Real.rpow_le_rpow_of_exponent_le r1 (show δ≤1 by linarith only [deltaHalf])
    rw [Real.rpow_one] at v; linarith only [v])
  have Rbig : 2001≤Real.sqrt (R:ℝ) := (Real.le_sqrt (by norm_num) rp.le).mpr (by
    nlinarith only [hmin,rsmall,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1000000) dr 8])
  have sqrtBound : (R:ℝ)^δ≤Real.sqrt R := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le r1 deltaHalf
  have upper : 1000*(r:ℝ)≤R := by
    nlinarith only [Nat.ceil_lt_add_one (Real.rpow_nonneg rp.le δ),sqrtBound,Rbig,Real.sq_sqrt rp.le,
      mul_le_mul_of_nonneg_right Rbig (Real.sqrt_nonneg (R:ℝ))]
  refine ⟨rlo,upper,?_⟩
  intro s band _
  let S := Real.log s
  let L := Real.log R
  have p := huge s band
  have S1 : 1≤S := (one_le_pow₀ d1 (n:=8)).trans p
  have Sp := zero_lt_one.trans_le S1
  have Lp : 0<L := (pow_pos dp 8).trans_le (huge R (by linarith only [upper,rmin]))
  have polynomial : D*(d:ℝ)^4≤S := by
    apply le_trans _ ((pow_le_pow_right₀ d1 (by decide : 5≤8)).trans p)
    nlinarith only [mul_le_mul_of_nonneg_right ((le_max_left ..).trans fixed) (pow_nonneg dp.le 4)]
  refine ⟨p,polynomial,?_⟩
  have small : 1/(d:ℝ)^3≤δ := by
    dsimp only [δ,γ]; rw [div_div,div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have a1 : (d:ℝ)+a+1≤2*d := by linarith only [(le_max_right ..).trans fixed]
    have t := mul_le_mul a1 (show (d:ℝ)+1≤2*d by linarith only [d1]) (by positivity) (by positivity)
    nlinarith only [t,mul_le_mul_of_nonneg_right dr (sq_nonneg (d:ℝ))]
  have sL := ((scales n beyond).2 gp band).1
  have bound : L≤(d:ℝ)^3*S := by
    have h := (mul_le_mul_of_nonneg_right small Lp.le).trans sL
    rw [one_div,mul_comm,← div_eq_mul_inv] at h
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos dp 3)).mp h
  have lg := Real.log_le_log Lp bound
  rw [Real.log_mul (pow_pos dp 3).ne' Sp.ne',Real.log_pow] at lg
  have h := Real.log_le_sub_one_of_pos (div_pos Sp (by norm_num : (0:ℝ)<1000))
  rw [Real.log_div Sp.ne' (by norm_num)] at h
  have large : 1000000*(d:ℝ)≤S := by
    apply le_trans _ ((pow_le_pow_right₀ d1 (by decide : 2≤8)).trans p)
    nlinarith only [mul_le_mul_of_nonneg_right dr dp.le]
  change 100*Real.log L≤S
  push_cast at lg
  nlinarith only [lg,h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000),Real.log_le_sub_one_of_pos dp,large,dr]

end Capacity.Paper62
