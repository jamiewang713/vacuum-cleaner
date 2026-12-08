import Paper62.HeavyBallHistoryHit

/-! The moving-buffer exponent and the dimension dependence of the cover on page 23. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Paper62

/-- A single dimension-independent coefficient pays for the spatial cover, the enlarged
caps and the factor from the rounded last-exit cutoff. -/
theorem heavy_ball_moving_buffer_scale {C : ℝ} (cp : 0<C) :
    ∃ L : ℝ, 0<L ∧ ∀ {d j : ℕ}, 7≤d → 1≤j → ∀ {s γ ξ : ℝ}, 1≤s →
      0≤γ → γ≤1 → 0≤ξ → ξ≤1/2 → ⌊(1/4096)*s^2/d⌋₊<j →
      let b := (j:ℝ)^(1/4:ℝ)
      let w := C*(s^γ+(j:ℝ)^ξ)
      (5000000*Real.sqrt d)^(8*d)*(max s (b+w+3))^6*(2*(w+2)/b)^(d-1) ≤
        Real.exp (L*d*Real.log (2*d))*(j:ℝ)^(3-((d:ℝ)-1)*(1/4-max (γ/2) ξ)) := by
  let A : ℝ := max 5000000 (200*(C+1))
  have A₁ : 5000000≤A := le_max_left .. 
  have A₂ : 200*(C+1)≤A := le_max_right .. 
  have Ap : 0<A := by linarith only [A₁]
  let L := 10*(1+Real.log A/Real.log 2)
  have lA := Real.log_nonneg (show 1≤A by linarith only [A₁])
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have Lp : 0<L := by dsimp [L]; positivity
  refine ⟨L,Lp,?_⟩
  intro d j hd hj s γ ξ s1 gp g1 ep e1 cutoff b w
  have dr : (7:ℝ)≤d := by exact_mod_cast hd
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have dp := zero_lt_one.trans_le d1
  have n1 : (1:ℝ)≤j := by exact_mod_cast hj
  have np := zero_lt_one.trans_le n1
  have sp := zero_lt_one.trans_le s1
  let κ := max (γ/2) ξ
  let D := A*d
  let U := (j:ℝ)^κ
  let V := (j:ℝ)^(1/2:ℝ)
  have Dp : 0<D := mul_pos Ap dp
  have U₁ : 1≤U := Real.one_le_rpow n1 (ep.trans (le_max_right ..))
  have V₁ : 1≤V := Real.one_le_rpow n1 (by norm_num)
  have UV : U≤V := Real.rpow_le_rpow_of_exponent_le n1 (max_le (by linarith only [g1]) e1)
  have bV : b≤V := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num : (1/4:ℝ)≤1/2)
  have bp : 0<b := Real.rpow_pos_of_pos np _
  have v2 : V^2=(j:ℝ) := by
    dsimp only [V]; rw [← Real.rpow_mul_natCast np.le,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,Real.rpow_one]
  have reach : s≤64*(d:ℝ)*V := by
    have t := (Nat.floor_lt (by positivity : 0≤(1/4096)*s^2/d)).mp cutoff
    have time := (div_lt_iff₀ dp).mp t
    have sq : s^2≤(64*(d:ℝ)*V)^2 := by
      rw [mul_pow,mul_pow,v2]
      nlinarith only [time,mul_le_mul_of_nonneg_right (le_self_pow₀ d1 (by decide : 2≠0)) np.le]
    exact le_of_not_gt fun h => (not_lt_of_ge sq) (pow_lt_pow_left₀ h (by positivity) (by decide))
  have growth : s^γ ≤ (64*(d:ℝ))*U := by
    have d64 : 1≤64*(d:ℝ) := by linarith only [d1]
    have base := Real.rpow_le_rpow sp.le reach gp
    rw [Real.mul_rpow (by positivity) (zero_le_one.trans V₁),show V^γ=(j:ℝ)^(γ/2) by
      dsimp [V]; rw [← Real.rpow_mul np.le]; congr 1; ring] at base
    apply base.trans
    apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le n1 (le_max_left ..)) (by positivity) (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le d64 g1
  have Wu : w≤(65*C*d)*U := by
    have t := add_le_add growth (Real.rpow_le_rpow_of_exponent_le n1 (le_max_right (γ/2) ξ))
    have enlarge := mul_le_mul_of_nonneg_right d1 (zero_le_one.trans U₁)
    dsimp only [w]; nlinarith only [mul_le_mul_of_nonneg_left t cp.le,mul_le_mul_of_nonneg_left enlarge cp.le]
  have denom : 2*(w+2) ≤ D*U := by
    have cover := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A₂ dp.le) (zero_le_one.trans U₁)
    have unit := (one_le_mul_of_one_le_of_one_le d1 U₁)
    dsimp only [D]
    nlinarith only [Wu,cover,unit,mul_nonneg cp.le (mul_nonneg dp.le (zero_le_one.trans U₁))]
  have height : max s (b+w+3) ≤ D*V := by
    have cover := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A₂ dp.le) (zero_le_one.trans V₁)
    have n := mul_le_mul_of_nonneg_left UV (by positivity : 0≤65*C*d)
    have v := mul_le_mul_of_nonneg_right d1 (zero_le_one.trans V₁)
    dsimp only [D]
    apply max_le <;> nlinarith only [cover,reach,Wu,n,bV,v,V₁,mul_nonneg cp.le (mul_nonneg dp.le (zero_le_one.trans V₁))]
  have Kbound : 5000000*Real.sqrt d ≤ D := by
    apply mul_le_mul A₁ _ (Real.sqrt_nonneg _) Ap.le
    exact Real.sqrt_le_iff.mpr ⟨dp.le,le_self_pow₀ d1 (by decide : 2≠0)⟩
  have wp : 0<w := by dsimp [w]; positivity
  have mp : 0<max s (b+w+3) := sp.trans_le (le_max_left ..)
  have logM := Real.log_le_log mp height
  have logw := Real.log_le_log (by positivity : 0<2*(w+2)) denom
  have logK := Real.log_le_log (by positivity : 0<5000000*Real.sqrt d) Kbound
  rw [Real.log_mul Dp.ne' (by positivity : V≠0),show Real.log V = (1/2)*Real.log j from Real.log_rpow np _] at logM
  rw [Real.log_mul Dp.ne' (show U≠0 from (zero_lt_one.trans_le U₁).ne'),show Real.log U=κ*Real.log j from Real.log_rpow np _] at logw
  have logD : Real.log D ≤ (1+Real.log A/Real.log 2)*Real.log (2*d) := by
    have ld := Real.log_natCast_nonneg d
    have id := div_mul_cancel₀ (Real.log A) l2.ne'
    dsimp only [D]; rw [Real.log_mul Ap.ne' dp.ne',Real.log_mul (by norm_num) dp.ne']
    nlinarith only [id,mul_nonneg (div_nonneg lA l2.le) ld,l2,ld]
  have D1 := one_le_mul_of_one_le_of_one_le (show 1≤A by linarith only [A₁]) d1
  have target := Real.log_nonneg D1
  have expBound : (8*(d:ℝ)+6+((d:ℝ)-1))*Real.log D ≤ L*d*Real.log (2*d) := by
    have same := mul_le_mul_of_nonneg_left logD (by positivity : 0≤10*(d:ℝ))
    dsimp only [L]
    nlinarith only [same,mul_nonneg (by linarith only [dr] : 0≤(d:ℝ)-5) target]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_div (by positivity) bp.ne',
    show Real.log b=(1/4)*Real.log j from Real.log_rpow np _,
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_rpow np,Nat.cast_sub (by omega : 1≤d)]
  push_cast
  change _ ≤ _ + (3-((d:ℝ)-1)*(1/4-κ))*Real.log j
  nlinarith only [mul_le_mul_of_nonneg_left logK (by positivity : 0≤8*(d:ℝ)),
    mul_le_mul_of_nonneg_left logw (by linarith only [dr] : 0≤(d:ℝ)-1),logM,expBound]

end Capacity.Paper62
