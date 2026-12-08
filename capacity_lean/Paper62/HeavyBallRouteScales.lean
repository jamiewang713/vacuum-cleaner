import Paper62.LargeRouteScales

/-! Scale comparisons for the Brownian source test on page 23. -/
noncomputable section
open Filter
namespace Capacity.Paper62

/-- Pay the physical comparison error uniformly at each radius above the exponential
cutoff. The exponent 0.48 applies to elapsed time. -/
theorem heavy_ball_route_error {h C : ℝ} (hp : 0<h) (cp : 0<C) :
    ∀ᶠ d : ℕ in atTop, ∀ x : ℝ, Real.exp (h*d)≤x → C*(8*x^2)^(0.48:ℝ)≤x/10000 := by
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hp
  filter_upwards [grow.eventually_ge_atTop (25*(Real.log C+0.48*Real.log 8+Real.log 10000))]
    with d large
  intro x hi
  have xp := (Real.exp_pos _).trans_le hi
  have logx := (Real.le_log_iff_exp_le xp).mpr hi
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul cp.ne' (by positivity),Real.log_rpow (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_div xp.ne' (by norm_num)]
  push_cast
  linarith only [large,logx]

/-- The late dyadic probability can be subtracted from any prescribed absolute
exponential route cost. -/
theorem heavy_ball_route_tail_cost {h C : ℝ} (hp : 0<h) (cp : 0<C) (B : ℝ) (Bp : 0≤B) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℝ, Real.exp (h*d)≤s →
      2*(40*C*s^(-(1/50):ℝ))^(d-2) ≤ Real.exp (-B*d)/4 := by
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hp
  filter_upwards [grow.eventually_ge_atTop (50*(Real.log (40*C)+2*B+4)),eventually_ge_atTop 6]
    with d large hd
  intro s hi
  have sp := (Real.exp_pos _).trans_le hi
  have logs := (Real.le_log_iff_exp_le sp).mpr hi
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_rpow sp,Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp,Nat.cast_sub (by omega : 2≤d)]
  push_cast
  have neg : Real.log (40*C)+ -(1/50:ℝ)*Real.log s ≤ -(2*B+4) := by linarith only [large,logs]
  have dr : (6:ℝ)≤d := by exact_mod_cast hd
  nlinarith only [mul_le_mul_of_nonneg_left neg (show 0≤(d:ℝ)-2 by linarith only [dr]),
    mul_le_mul_of_nonneg_right dr Bp,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),dr,Bp]

/-- Actual rounded cut, inward arrival, and holding durations. -/
theorem heavy_ball_inward_clocks {h : ℝ} (hp : 0<h) : ∀ᶠ d : ℕ in atTop,
    ∀ s R : ℝ, Real.exp (h*d)≤s → 1000*s≤R →
    let T := ⌊(1/4096)*s^2/d⌋₊
    let q := ⌈40*s^2/d⌉₊/2
    let H := 2*⌈R^2/d⌉₊
    let k := (2*H+4)/5
    q<k ∧ k<T+H ∧ R/2≤Real.sqrt d*Real.sqrt (k-q : ℕ) ∧
      Real.sqrt d*Real.sqrt (k-q : ℕ)≤2*R ∧ Real.sqrt d*Real.sqrt (T+H-q : ℕ)≤2*R := by
  filter_upwards [eventually_ge_atTop 1,large_route_scales hp] with d hd scale
  intro s R hs small T q H k
  have sp := (Real.exp_pos _).trans_le hs
  have rp : 0<R := by linarith only [sp,small]
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have sc := scale (N:=⌈100*R^2⌉₊) hs small (Nat.le_ceil _)
  have hT := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity : 0≤(1/4096)*s^2/d))
  change (T:ℝ)*d ≤ _ at hT
  have hq : (q:ℝ)*d ≤ 40*s^2+d := by
    have c := Nat.ceil_lt_add_one (by positivity : 0≤40*s^2/d)
    have l : (q:ℝ)≤⌈40*s^2/d⌉₊ := Nat.cast_le.mpr (Nat.div_le_self _ 2)
    nlinarith only [mul_le_mul_of_nonneg_right (l.trans c.le) dp.le,div_mul_cancel₀ (40*s^2) dp.ne']
  have dh : R^2 ≤ ((H:ℝ)/2)*d ∧ ((H:ℝ)/2)*d≤R^2+d := by
    have c := Nat.le_ceil (R^2/d)
    have c' := Nat.ceil_lt_add_one (by positivity : 0≤R^2/d)
    dsimp only [H]; push_cast
    constructor <;> nlinarith only [(div_le_iff₀ dp).mp c,mul_le_mul_of_nonneg_right c'.le dp.le,
      div_mul_cancel₀ (R^2) dp.ne']
  have ks : 2*(H:ℝ) ≤ 5*(k:ℝ) ∧ 5*(k:ℝ)≤2*H+4 := by
    constructor
    · exact_mod_cast (show 2*H≤5*k by dsimp only [k]; omega)
    · exact_mod_cast (show 5*k≤2*H+4 by dsimp only [k]; omega)
  have D := sc.step_radius
  have dim : (256:ℝ)*d ≤ R := by exact_mod_cast D
  have d1 : (1:ℝ)≤d := by exact_mod_cast hd
  have ds : (d:ℝ) ≤ R^2/100 := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0≤256*(d:ℝ)) dim 2,le_self_pow₀ d1 (by decide : 2≠0)]
  have rs := pow_le_pow_left₀ (by positivity : 0≤1000*s) small 2
  have low : (R/2)^2 ≤ ((k:ℝ)-q)*d := by
    nlinarith only [mul_le_mul_of_nonneg_right ks.1 dp.le,dh.1,hq,rs,ds]
  have qk : q<k := by
    exact_mod_cast (lt_of_not_ge fun fail : (k:ℝ)≤q => by
      nlinarith only [low,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr fail) dp.le,sq_pos_of_pos rp])
  have kH : k<T+H := by
    have big := sc.avoid_lt_half
    change ⌈40*s^2/d⌉₊ < H/2 at big
    have pos := sc.cutoff_lt_cut
    change T<q at pos
    dsimp only [k]; omega
  have rootup (n : ℕ) (size : (n:ℝ)*d ≤ (2*R)^2) : Real.sqrt d*Real.sqrt n ≤ 2*R := by
    rw [← Real.sqrt_mul dp.le]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [size]⟩
  refine ⟨qk,kH,?_,rootup _ ?_,rootup _ ?_⟩
  · rw [← Real.sqrt_mul dp.le]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [Nat.cast_sub qk.le]; linarith only [low]
  · rw [Nat.cast_sub qk.le]
    nlinarith only [mul_le_mul_of_nonneg_right ks.2 dp.le,dh.2,ds,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) dp.le,sq_nonneg R]
  · rw [Nat.cast_sub (qk.le.trans kH.le),Nat.cast_add]
    nlinarith only [hT,dh.2,rs,ds,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) dp.le]

end Capacity.Paper62
