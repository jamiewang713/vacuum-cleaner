import Paper62.HeavyBallJumpScales
import Paper62.HeavyBallRouteScales

/-! Widths of the history, return and search-ball buffers at the source clock. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem heavy_ball_source_widths {α J C : ℝ} (hα : 0<α) (jp : 0<J) (cp : 0<C) (K : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {s R γ ξ : ℝ}, 1≤s → 1000*s≤R → 0≤γ → γ≤1/5 →
      0≤ξ → 2*ξ≤γ/2 →
      let ℓ := s^γ
      (d:ℝ)^(-K)*Real.exp (α*d)≤Real.log ℓ →
      let e := fun i : ℕ => ℓ/2+J*(s^2+i)^ξ
      let w := fun i : ℕ => (10+2*J)*(ℓ+(i:ℝ)^ξ)
      let D := max C (2*J)
      let T := ⌊(1/4096)*s^2/d⌋₊
      let H := 2*⌈R^2/d⌉₊
      s≤T ∧ ℓ≤s ∧ (∀ i≤T, 5+e i≤ℓ) ∧ D*(T:ℝ)^(0.48:ℝ)≤s/8 ∧
      D*((T+H:ℕ):ℝ)^(0.48:ℝ)≤R/10000 ∧ Real.sqrt R≤R/2 ∧
      (∀ i≤T+H, max ℓ (5+e i)+1≤R/10000) ∧
      (∀ i : ℕ, max ℓ (5+e i)+1≤w i) ∧
      (∀ i : ℕ, 5+e i+1≤3*s+D*(i:ℝ)^(0.48:ℝ)) := by
  let D := max C (2*J)
  have Dp : 0<D := cp.trans_le (le_max_left ..)
  filter_upwards [entrance_log_scale hα K 3,eventually_ge_atTop 4096,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (10000*(J+1)),large_route_scales (by norm_num : (0:ℝ)<1),
    heavy_ball_route_error (by norm_num : (0:ℝ)<1) (show 0<4*D by positivity)] with d grow hd jd clocks coverError
  intro s R γ ξ s1 ratio gp g1 xp xg ℓ range e w D' T H
  have dr : (4096:ℝ)≤d := by exact_mod_cast hd
  have dp : 0<(d:ℝ) := by linarith only [dr]
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have sp := zero_lt_one.trans_le s1
  have rp : 0<R := by linarith only [ratio,sp]
  have lp : 0<ℓ := Real.rpow_pos_of_pos sp _
  have ls : ℓ≤s := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s1 (by linarith only [g1] : γ≤1)
  have long := grow.trans range
  have big : (d:ℝ)^3 ≤ ℓ := long.trans (by linarith only [Real.log_le_sub_one_of_pos lp])
  have sdim : 8192*(d:ℝ)≤s := by
    nlinarith only [big,ls,mul_le_mul_of_nonneg_right dr dp.le,mul_le_mul_of_nonneg_right dr (sq_nonneg (d:ℝ))]
  have Tlo : s≤T := by
    have low := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one ((1/4096)*s^2/d))
    change (1/4096)*s^2 < ((T:ℝ)+1)*d at low
    nlinarith only [mul_le_mul_of_nonneg_right sdim sp.le,mul_le_mul_of_nonneg_right s1 dp.le,low,dp]
  have st : Real.exp (1*(d:ℝ)) ≤ s := by
    apply (Real.le_log_iff_exp_le sp).mp
    linarith only [long,Real.log_le_log lp ls,le_self_pow₀ d1 (by decide : 3≠0)]
  have Tmin : (T:ℝ)≤s^2 := by
    have t := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity : 0≤(1/4096)*s^2/d))
    change (T:ℝ)*d≤_ at t
    nlinarith only [t,mul_le_mul_of_nonneg_left d1 (Nat.cast_nonneg (α:=ℝ) T),sq_nonneg s]
  have root : (d:ℝ)≤Real.sqrt ℓ := (Real.le_sqrt dp.le lp.le).mpr
    (by nlinarith only [big,mul_le_mul_of_nonneg_right d1 (sq_nonneg (d:ℝ))])
  have pay : 5+ℓ/2+2*J*Real.sqrt ℓ ≤ ℓ := by
    nlinarith only [mul_le_mul_of_nonneg_right (jd.trans root) (Real.sqrt_nonneg ℓ),Real.sq_sqrt lp.le,root,dr,jp]
  have smallℓ : ℓ≤s/20 := by
    have sq : ℓ≤Real.sqrt s := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le s1 (by linarith only [g1])
    have rootS : 20≤Real.sqrt s := (Real.le_sqrt (by norm_num) sp.le).mpr (by linarith only [sdim,dr])
    nlinarith only [sq,Real.sq_sqrt sp.le,mul_le_mul_of_nonneg_right rootS (Real.sqrt_nonneg s)]
  have x1 : ξ≤1 := by linarith only [xg,g1]
  have scale (i : ℕ) : (s^2+(i:ℝ))^ξ ≤ 2*max (Real.sqrt ℓ) ((i:ℝ)^ξ) := by
    have two : (2:ℝ)^ξ≤2 := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) x1
    have smallp : (s^2)^ξ≤Real.sqrt ℓ := by
      rw [← Real.rpow_natCast_mul sp.le,Real.sqrt_eq_rpow,show ℓ=s^γ by rfl,← Real.rpow_mul sp.le]
      exact Real.rpow_le_rpow_of_exponent_le s1 (by linarith only [xg])
    by_cases front : (i:ℝ)≤s^2
    · have h := Real.rpow_le_rpow (by positivity) (show s^2+(i:ℝ)≤2*s^2 by linarith only [front]) xp
      rw [Real.mul_rpow (by norm_num) (sq_nonneg s)] at h
      exact h.trans (mul_le_mul two (smallp.trans (le_max_left ..)) (by positivity) (by norm_num))
    · have h := Real.rpow_le_rpow (by positivity) (show s^2+(i:ℝ)≤2*i by linarith only [lt_of_not_ge front]) xp
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h
      exact h.trans (mul_le_mul two (le_max_right ..) (by positivity) (by norm_num))
  have first (i : ℕ) (hi : (i:ℝ)≤s^2) : 5+e i≤ℓ := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hi xp
    rw [← Real.rpow_natCast_mul sp.le] at h
    have b : (i:ℝ)^ξ≤Real.sqrt ℓ := by
      rw [Real.sqrt_eq_rpow,show ℓ=s^γ by rfl,← Real.rpow_mul sp.le]
      exact h.trans (Real.rpow_le_rpow_of_exponent_le s1 (by linarith only [xg]))
    have v := scale i
    rw [max_eq_left b] at v
    dsimp only [e]
    linarith only [mul_le_mul_of_nonneg_left v jp.le,pay]
  have global (i : ℕ) (hi : s^2<(i:ℝ)) : 5+e i+1≤6+ℓ/2+2*J*(i:ℝ)^(0.48:ℝ) := by
    have n1 : 1≤(i:ℝ) := (one_le_pow₀ s1).trans hi.le
    have p := Real.rpow_le_rpow (by positivity) (show s^2+(i:ℝ)≤2*i by linarith only [hi]) xp
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at p
    have t : (2:ℝ)^ξ≤2 := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) x1
    have v := p.trans (mul_le_mul t (Real.rpow_le_rpow_of_exponent_le n1 (by linarith only [xg,g1] : ξ≤0.48)) (by positivity) (by norm_num))
    dsimp only [e]
    linarith only [mul_le_mul_of_nonneg_left v jp.le]
  have extra : ℓ+1≤R/15000 := by linarith only [smallℓ,ratio,dr,sdim]
  have Dj : 2*J≤D' := le_max_right .. 
  have DP : 0<D' := Dp
  have cmp (x : ℝ) (hx : Real.exp (1*(d:ℝ))≤x) : (4*D')*(8*x^2)^(0.48:ℝ)≤x/10000 := by
    exact coverError x hx
  have sc := clocks (N:=⌈100*R^2⌉₊) st ratio (Nat.le_ceil _)
  have rs := st.trans (by linarith only [ratio,sp] : s≤R)
  have err (i : ℕ) (hi : i≤T+H) : 4*D'*(i:ℝ)^(0.48:ℝ) ≤ R/10000 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le.mpr hi).trans sc.horizon_size)
      (by norm_num : (0:ℝ)≤0.48)) (by positivity)).trans (cmp R rs)
  have tail (i : ℕ) : 5+e i+1≤w i := by
    have v := scale i
    have rootℓ : Real.sqrt ℓ ≤ ℓ := by
      nlinarith only [Real.sq_sqrt lp.le,root,dr,mul_le_mul_of_nonneg_right (show 1≤Real.sqrt ℓ by linarith only [root,dr]) (Real.sqrt_nonneg ℓ)]
    have bound := v.trans (mul_le_mul_of_nonneg_left (max_le (by linarith only [rootℓ,Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) i) ξ])
      (by linarith only [lp]) : max (Real.sqrt ℓ) ((i:ℝ)^ξ)≤ ℓ+(i:ℝ)^ξ) (by norm_num : (0:ℝ)≤2))
    dsimp only [e,w]
    nlinarith only [mul_le_mul_of_nonneg_left bound jp.le,Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) i) ξ,
      big,le_self_pow₀ d1 (by decide : 3≠0),dr]
  refine ⟨Tlo,ls,fun i hi => first i ((Nat.cast_le.mpr hi).trans Tmin),?_,?_,?_,?_,?_,?_⟩
  · have h := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Tmin.trans
      (by linarith only [sq_nonneg s] : s^2≤8*s^2)) (by norm_num : (0:ℝ)≤0.48)) (by positivity : 0≤4*D')).trans (cmp s st)
    linarith only [h,sp]
  · linarith only [err (T+H) le_rfl,rp]
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [ratio,s1] : (4:ℝ)≤R) rp.le]
  · intro i hi
    rw [← max_add_add_right]; apply max_le (by linarith only [extra,rp])
    by_cases front : (i:ℝ)≤s^2
    · linarith only [first i front,extra,rp]
    · have room := err i hi
      nlinarith only [global i (lt_of_not_ge front),extra,room,rp,dr,sdim,ratio,
        mul_le_mul_of_nonneg_right Dj (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) i) (0.48:ℝ))]
  · intro i
    have l : ℓ+1≤w i := by
      dsimp [w]; nlinarith only [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) i) ξ,
        mul_nonneg jp.le (add_nonneg lp.le (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) i) ξ)),big,dr,le_self_pow₀ d1 (by decide : 3≠0)]
    rw [← max_add_add_right]; exact max_le l (tail i)
  · intro i
    by_cases front : (i:ℝ)≤s^2
    · linarith only [first i front,ls,s1,mul_nonneg DP.le (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) i) (0.48:ℝ))]
    · linarith only [global i (lt_of_not_ge front),ls,sdim,dr,
        mul_le_mul_of_nonneg_right Dj (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) i) (0.48:ℝ))]

end Capacity.Paper62
