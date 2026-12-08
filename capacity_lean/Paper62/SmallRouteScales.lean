import Paper62.RouteComparison

/-! The cutoffs and error margins for the small-radius test of Proposition 4.1. -/
noncomputable section
open Filter
namespace Capacity.Paper62

/-- Numerical conditions used to pass from a Brownian route to a fresh path.
The following theorem verifies them for the manuscript's three integer times. -/
structure SmallRouteScales (d N : ℕ) (R s h : ℝ) (T m H : ℕ) : Prop where
  dimension : 0 < d
  radius : 0 < R
  testRadius : 0 < s
  cutoff_pos : 0 < T
  cutoff_large : Real.exp (h*d) ≤ T
  cutoff_early : 512*(1+4)*d*(T:ℝ) ≤ s^2
  cutoff_error : (T:ℝ)^(2/5:ℝ) ≤ s/4
  start_slack : 3*unitVolumeRadius d+3 ≤ s/4
  start_radius : s+3*unitVolumeRadius d+3 ≤ R/d
  avoidance : s^2 ≤ m
  cutoff_le_avoidance : T ≤ m
  avoidance_before_half : m < H/2
  terminal_start : (R/d)^2 ≤ (H/2:ℕ)
  terminal_end : ((T+H:ℕ):ℝ) ≤ 8*(R/d)^2
  horizon : T+H ≤ N
  final_error : ((T+H:ℕ):ℝ)^(2/5:ℝ) ≤ R/(4*d)
  step_radius : 256*d ≤ R
  clearance : 3*(R/(4*d))+Real.sqrt R ≤ R

set_option maxHeartbeats 1000000 in
theorem small_route_scales {h A : ℝ} (hh : 0 < h) (hA : h ≤ A) : ∀ᶠ d : ℕ in atTop,
    ∀ {R s : ℝ} {N : ℕ}, Real.exp (2*A*d) ≤ R → 100*R^2 ≤ N →
      Real.exp (h*d) ≤ s → s ≤ 2*Real.exp (A*d) →
      SmallRouteScales d N R s h ⌊(1/4096)*s^2/d⌋₊ ⌈40*s^2⌉₊ (2*⌈(R/d)^2⌉₊) := by
  have grow := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 (Real.one_lt_exp_iff.mpr hh)).bound
    (by norm_num : (0:ℝ)<1/10000000)
  filter_upwards [grow,eventually_ge_atTop 8] with d grow hd
  intro R s N hR hN hslo hshi
  have dr : (8:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  have dom : (d:ℝ) ≤ 1/10000000*Real.exp (h*d) := by
    rw [mul_comm h,Real.exp_nat_mul]
    simpa only [pow_one,Real.norm_of_nonneg (Nat.cast_nonneg d),Real.norm_of_nonneg (pow_nonneg (Real.exp_pos h).le d)] using grow
  let b := Real.exp (A*d)
  let a := R/d
  let T := ⌊(1/4096)*s^2/d⌋₊
  let H := 2*⌈a^2⌉₊
  have eb : Real.exp (h*d) ≤ b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  have bpos : 0 < b := Real.exp_pos _
  have b2 : b^2 ≤ R := by
    convert hR using 1
    dsimp [b]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have rp : 0 < R := (sq_pos_of_pos bpos).trans_le b2
  have ap : 0 < a := div_pos rp dp
  have au : a*d=R := div_mul_cancel₀ _ dp.ne'
  have bbig : 10000000*(d:ℝ) ≤ b := by linarith
  have sbig : 10000000*(d:ℝ) ≤ s := by linarith
  have sp : 0 < s := (Real.exp_pos _).trans_le hslo
  have sa : 100*s ≤ a := by
    apply (le_div_iff₀ dp).mpr
    change s ≤ 2*b at hshi
    nlinarith only [b2,mul_le_mul_of_nonneg_right hshi dp.le,mul_le_mul_of_nonneg_right bbig bpos.le,mul_nonneg bpos.le dp.le]
  have aR : 8*a ≤ R := by nlinarith only [au,mul_le_mul_of_nonneg_left dr ap.le]
  have sqS := sq_nonneg s
  have sone : 1 ≤ s := by linarith
  have Tlo : s ≤ T := by
    have scale : 2*s ≤ (1/4096)*s^2/d :=
      (le_div_iff₀ dp).mpr (by nlinarith [mul_le_mul_of_nonneg_right sbig sp.le])
    have floor := Nat.lt_floor_add_one ((1/4096)*s^2/d)
    dsimp [T]; linarith
  have Tu := Nat.floor_le (show 0 ≤ (1/4096:ℝ)*s^2/d by positivity)
  have Tbudget := (le_div_iff₀ dp).mp Tu
  change (T:ℝ)*d ≤ (1/4096)*s^2 at Tbudget
  have Tsq : (T:ℝ) ≤ s^2 := by nlinarith [mul_le_mul_of_nonneg_left dr (Nat.cast_nonneg T)]
  have saSq := pow_le_pow_left₀ (show 0 ≤ 100*s by positivity) sa 2
  have aa : 1 ≤ a^2 := by nlinarith only [saSq,sone,sq_nonneg (s-1)]
  have hh : H/2 = ⌈a^2⌉₊ := by dsimp [H]; omega
  have floor := Nat.le_ceil (a^2)
  have ceil := (Nat.ceil_lt_add_one (sq_nonneg a))
  have mh := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ)≤40) sqS)
  have ms := Nat.le_ceil (40*s^2)
  have upper : ((T+H:ℕ):ℝ) ≤ 8*a^2 := by dsimp [H]; push_cast; nlinarith
  have margin (x : ℝ) (hx : 1000000 ≤ x) : (8*x^2)^(2/5:ℝ) ≤ x/4 := by
    have xp : 0 < x := by linarith
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (show (0:ℝ)<5 by norm_num)).mp
    rw [← Real.rpow_mul (by positivity),show (2/5:ℝ)*5=2 by norm_num,Real.rpow_two,
      show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
    nlinarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ x^4 by positivity)]
  have rad := normalized_ball_radius_upper (by omega : 0<d) (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius (by omega : 0<d) 0)
  have ad : unitVolumeRadius d ≤ d := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d),sq_nonneg (Real.sqrt d-1)]
  have hcut : (0:ℝ) < T := sp.trans_le Tlo
  refine ⟨by omega,rp,sp,by exact_mod_cast hcut,hslo.trans Tlo,by nlinarith only [Tbudget,sqS],?_,by linarith,by linarith,
    by linarith,?_,?_,?_,upper,?_,?_,by linarith,?_⟩
  · apply (Real.rpow_le_rpow (Nat.cast_nonneg T) (show (T:ℝ) ≤ 8*s^2 by linarith) (by norm_num : (0:ℝ)≤2/5)).trans
    exact margin s (by linarith)
  · exact_mod_cast (Tsq.trans (by linarith : s^2 ≤ (⌈40*s^2⌉₊:ℝ)))
  · rw [hh]
    exact_mod_cast (show (⌈40*s^2⌉₊:ℝ) < ⌈a^2⌉₊ by nlinarith)
  · rw [hh]; exact floor
  · have sqR := pow_le_pow_left₀ (show 0≤8*a by positivity) aR 2
    exact_mod_cast (upper.trans (by nlinarith : 8*a^2 ≤ (N:ℝ)))
  · have u := (Real.rpow_le_rpow (Nat.cast_nonneg _) upper (by norm_num : (0:ℝ)≤2/5)).trans (margin a (by linarith))
    exact u.trans_eq (by change (R/d)/4 = R/(4*d); ring)
  · have root : Real.sqrt R ≤ R/2 := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith [mul_nonneg rp.le (show 0 ≤ R-4 by linarith)]⟩
    rw [show R/(4*d) = a/4 by dsimp [a]; ring]
    linarith

end Capacity.Paper62
