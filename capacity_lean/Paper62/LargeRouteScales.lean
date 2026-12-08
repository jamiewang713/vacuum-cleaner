import Paper62.SmallRouteScales

/-! Durations, rounding and comparison clearances for both large-radius
routes in Proposition 4.1. All radii in this module are physical. -/
noncomputable section
open Filter
namespace Capacity.Paper62

structure LargeRouteScales (d N : ℕ) (R s h : ℝ) (T m H : ℕ) : Prop where
  dimension : 0 < d
  radius : 0 < R
  testRadius : 0 < s
  radius_ratio : 1000*s ≤ R
  start_slack : 3*unitVolumeRadius d+3 ≤ s/5
  cutoff_large : Real.exp (h*d) ≤ T
  cutoff_error : (T:ℝ)^(2/5:ℝ) ≤ s/5
  cutoff_pos : 0 < T
  cutoff_lt_cut : T < m/2
  cut_cap : ((m/2:ℕ):ℝ) ≤ s^2
  avoid_lt_half : m < H/2
  half_lt_end : H/2 < T+H
  early_lower : s/100 ≤ Real.sqrt d*Real.sqrt T
  early_upper : Real.sqrt d*Real.sqrt T ≤ s
  entrance_lower : s ≤ Real.sqrt d*Real.sqrt (m/2-T:ℕ)
  entrance_upper : Real.sqrt d*Real.sqrt (m/2-T:ℕ) ≤ 5*s
  travel_lower : s ≤ Real.sqrt d*Real.sqrt (m-T:ℕ)
  travel_upper : Real.sqrt d*Real.sqrt (m-T:ℕ) ≤ 7*s
  inward_lower : R/2 ≤ Real.sqrt d*Real.sqrt (H/2-m/2:ℕ)
  inward_upper : Real.sqrt d*Real.sqrt (H/2-m/2:ℕ) ≤ 2*R
  hold_upper : Real.sqrt d*Real.sqrt (T+H-H/2:ℕ) ≤ 2*R
  stay_upper : Real.sqrt d*Real.sqrt (T+H-m:ℕ) ≤ 2*R
  horizon : T+H ≤ N
  horizon_size : ((T+H:ℕ):ℝ) ≤ 8*R^2
  final_error : ((T+H:ℕ):ℝ)^(2/5:ℝ) ≤ R/10000
  step_radius : 256*d ≤ R
  clearance : 3*(R/10000)+Real.sqrt R ≤ R

set_option maxHeartbeats 800000 in
theorem large_route_scales {h : ℝ} (hh : 0 < h) : ∀ᶠ d : ℕ in atTop,
    ∀ {s R : ℝ} {N : ℕ}, Real.exp (h*d) ≤ s → 1000*s ≤ R → 100*R^2 ≤ N →
      LargeRouteScales d N R s h ⌊(1/4096)*s^2/d⌋₊ ⌈40*s^2/d⌉₊ (2*⌈R^2/d⌉₊) := by
  have grow := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 (Real.one_lt_exp_iff.mpr hh)).bound
    (by norm_num : (0:ℝ)<1/100000000000000000000000000)
  filter_upwards [grow,eventually_ge_atTop 64] with d grow hd
  intro s R N hlo ratio hN
  have dr : (64:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  have sp := (Real.exp_pos _).trans_le hlo
  have rp : 0 < R := by linarith
  have dom : (d:ℝ) ≤ 1/100000000000000000000000000*Real.exp (h*d) := by
    rw [mul_comm h,Real.exp_nat_mul]
    simpa only [pow_one,Real.norm_of_nonneg (Nat.cast_nonneg d),Real.norm_of_nonneg (pow_nonneg (Real.exp_pos h).le d)] using grow
  have big : 100000000000000000000000000*(d:ℝ) ≤ s := by linarith
  let T := ⌊(1/4096)*s^2/d⌋₊
  let m := ⌈40*s^2/d⌉₊
  let H := 2*⌈R^2/d⌉₊
  let q := m/2
  let k := H/2
  have half : k = ⌈R^2/d⌉₊ := by dsimp [k,H]; omega
  have hH : H=2*k := by rw [half]
  have sqs := sq_nonneg s
  have large : 10000*(d:ℝ)*s ≤ s^2 := by nlinarith only [mul_le_mul_of_nonneg_right big sp.le,mul_nonneg dp.le sp.le]
  have ds : 10000*(d:ℝ) ≤ s^2 := by nlinarith only [large,mul_le_mul_of_nonneg_left (by linarith : 1 ≤ s) dp.le]
  have ss := pow_le_pow_left₀ (show 0 ≤ 1000*s by positivity) ratio 2
  have Tlo : (1/4096)*s^2 ≤ ((T:ℝ)+1)*d :=
    (div_le_iff₀ dp).mp (Nat.lt_floor_add_one ((1/4096)*s^2/d)).le
  have Thi : (T:ℝ)*d ≤ (1/4096)*s^2 := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity))
  have mlo : 40*s^2 ≤ (m:ℝ)*d := (div_le_iff₀ dp).mp (Nat.le_ceil _)
  have mhi : (m:ℝ)*d ≤ 40*s^2+d := by
    have ceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 40*s^2/d)
    apply (le_div_iff₀ dp).mp
    change (⌈40*s^2/d⌉₊:ℝ) ≤ _
    rw [add_div,div_self dp.ne']; exact ceil.le
  have klo : R^2 ≤ (k:ℝ)*d := by rw [half]; exact (div_le_iff₀ dp).mp (Nat.le_ceil _)
  have khi : (k:ℝ)*d ≤ R^2+d := by
    rw [half]; apply (le_div_iff₀ dp).mp
    rw [add_div,div_self dp.ne']; exact (Nat.ceil_lt_add_one (by positivity)).le
  have qm : 2*(q:ℝ) ≤ m := by exact_mod_cast (show 2*q ≤ m by dsimp [q]; omega)
  have mq : (m:ℝ) ≤ 2*q+1 := by exact_mod_cast (show m ≤ 2*q+1 by dsimp [q]; omega)
  have qlo := mul_le_mul_of_nonneg_right mq dp.le
  have qhi := mul_le_mul_of_nonneg_right qm dp.le
  have tq : T < q := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply lt_of_mul_lt_mul_right (a := (d:ℝ)) _ dp.le
    nlinarith only [Thi,mlo,qlo,ds,sq_pos_of_pos sp]
  have mk : m < k := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply lt_of_mul_lt_mul_right (a := (d:ℝ)) _ dp.le
    nlinarith only [mhi,klo,ss,ds,sq_pos_of_pos sp]
  have qlem : q ≤ m := Nat.div_le_self .. 
  have kS : k < T+H := by omega
  have Scap : ((T+H:ℕ):ℝ) ≤ 8*R^2 := by
    rw [hH]; push_cast
    have td := mul_le_mul_of_nonneg_left dr (Nat.cast_nonneg T)
    have kd := mul_le_mul_of_nonneg_left dr (Nat.cast_nonneg k)
    nlinarith only [td,kd,Thi,khi,ds,ss,sqs]
  have st : s ≤ T := by
    apply le_of_mul_le_mul_right (a := (d:ℝ)) _ dp
    nlinarith only [Tlo,large,mul_le_mul_of_nonneg_left (show 1 ≤ s by linarith) dp.le]
  have rad := normalized_ball_radius_upper (by omega : 0<d) (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius (by omega : 0<d) 0)
  have ad : unitVolumeRadius d ≤ d := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg d),sq_nonneg (Real.sqrt d-1)]
  have rootlo (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (scale : a^2 ≤ (n:ℝ)*d) :
      a ≤ Real.sqrt d*Real.sqrt n := by
    rw [← Real.sqrt_mul dp.le]; apply (Real.le_sqrt ha (by positivity)).mpr; linarith
  have rootup (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (scale : (n:ℝ)*d ≤ a^2) :
      Real.sqrt d*Real.sqrt n ≤ a := by
    rw [← Real.sqrt_mul dp.le]; apply (Real.sqrt_le_iff).mpr ⟨ha,?_⟩; linarith
  have margin (x : ℝ) (hx : 100000000000000000000000000 ≤ x) : (8*x^2)^(2/5:ℝ) ≤ x/10000 := by
    have xp : 0 < x := by linarith
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (show (0:ℝ)<5 by norm_num)).mp
    rw [← Real.rpow_mul (by positivity),show (2/5:ℝ)*5=2 by norm_num,Real.rpow_two,
      show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
    nlinarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ x^4 by positivity)]
  have tsmall : (T:ℝ) ≤ 8*s^2 := by nlinarith only [Thi,mul_le_mul_of_nonneg_left dr (Nat.cast_nonneg T),sqs]
  have er := (Real.rpow_le_rpow (Nat.cast_nonneg _) tsmall (by norm_num : (0:ℝ) ≤ 2/5)).trans (margin s (by linarith))
  have tp := sp.trans_le st
  refine ⟨by omega,rp,sp,ratio,by linarith,hlo.trans st,by linarith,by exact_mod_cast tp,tq,?_,mk,kS,
    rootlo _ _ (by positivity) (by nlinarith only [Tlo,ds]),rootup _ _ sp.le (by linarith [Thi]),?_,?_,?_,?_,?_,?_,?_,?_,
    by exact_mod_cast Scap.trans (by linarith [sq_nonneg R] : 8*R^2 ≤ N),Scap,?_,by linarith,?_⟩
  · dsimp only [q] at qhi ⊢
    nlinarith only [mul_le_mul_of_nonneg_left dr (Nat.cast_nonneg (m/2)),qhi,mhi,ds,sqs]
  · apply rootlo _ _ sp.le; rw [Nat.cast_sub tq.le]; nlinarith only [qlo,mlo,Thi,ds,sqs]
  · apply rootup _ _ (by positivity); rw [Nat.cast_sub tq.le]; nlinarith only [qhi,mhi,ds,mul_nonneg (Nat.cast_nonneg T) dp.le]
  · apply rootlo _ _ sp.le; rw [Nat.cast_sub (tq.le.trans qlem)]; nlinarith only [Thi,mlo,sqs]
  · apply rootup _ _ (by positivity); rw [Nat.cast_sub (tq.le.trans qlem)]; nlinarith only [mhi,ds,mul_nonneg (Nat.cast_nonneg T) dp.le]
  · apply rootlo _ _ (by positivity); rw [Nat.cast_sub (qlem.trans mk.le)]; nlinarith only [klo,qhi,mhi,ss,ds,sqs]
  · apply rootup _ _ (by positivity); rw [Nat.cast_sub (qlem.trans mk.le)]; nlinarith only [khi,ss,ds,sqs,mul_nonneg (Nat.cast_nonneg q) dp.le]
  · apply rootup _ _ (by positivity); rw [Nat.cast_sub kS.le,Nat.cast_add,hH]; push_cast
    nlinarith only [Thi,khi,ss,ds,sqs]
  · apply rootup _ _ (by positivity); rw [Nat.cast_sub (mk.le.trans kS.le),Nat.cast_add,hH]; push_cast
    nlinarith only [Thi,khi,ss,ds,sqs,mul_nonneg (Nat.cast_nonneg m) dp.le]
  · exact (Real.rpow_le_rpow (Nat.cast_nonneg _) Scap (by norm_num : (0:ℝ)≤2/5)).trans (margin R (by linarith))
  · have root : Real.sqrt R ≤ R/2 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_nonneg rp.le (show 0 ≤ R-4 by linarith)]⟩
    linarith

end Capacity.Paper62
