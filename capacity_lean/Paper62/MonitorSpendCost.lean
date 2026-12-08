import Paper62.SpatialPacking

/-! Logarithmic factors and spend cost for the single-monitor estimate (4.5). -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Paper62

theorem monitor_log_volume {d : ℕ} (hd : 25 ≤ d) (x : Space d) {s R : ℝ}
    (hs : 0 < s) (hsR : s ≤ R) (hlog : 1 ≤ Real.log R) :
    1+Real.log (2+volume.real (ball x (2*s))) ≤ 5*d*Real.log R := by
  have dp : 0 < d := by omega
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have rp := hs.trans_le hsR
  have one : 1 ≤ R := by linarith [Real.log_le_sub_one_of_pos rp]
  have rad := unitVolumeRadius_ge_sqrt_div_five dp
  have root : 5 ≤ Real.sqrt (d:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hd)
  have a : 1 ≤ unitVolumeRadius d := by linarith
  have ha := unitVolumeRadius_pos d
  have vol : volume.real (ball x (2*s)) ≤ (2*R)^d := by
    rw [Measure.real,Measure.addHaar_ball_center volume,volume_ball_from_normalized (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius dp 0)
      (show 0 < 2*s by positivity),ENNReal.toReal_ofReal (by positivity)]
    exact pow_le_pow_left₀ (div_nonneg (by positivity) (unitVolumeRadius_pos d).le) ((div_le_self (by positivity) a).trans (by linarith)) d
  have p : 1 ≤ (2*R)^d := one_le_pow₀ (by linarith)
  have sum : 2+volume.real (ball x (2*s)) ≤ 3*(2*R)^d := by linarith
  have logs := Real.log_le_log (show 0 < 2+volume.real (ball x (2*s)) by linarith [measureReal_nonneg (μ:=volume) (s:=ball x (2*s))]) sum
  rw [Real.log_mul (by norm_num) (pow_pos (by positivity) _).ne',Real.log_pow,Real.log_mul (by norm_num) rp.ne'] at logs
  have r := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) d)
  have two := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) d)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem monitor_spend_ratio {d H : ℕ} (hd : 0 < d) {R : ℝ} (dr : (d:ℝ) ≤ R)
    (hlog : 1 ≤ Real.log R) (dur : (R/d)^2 ≤ H) :
    (⌈R^2*(Real.log R)^3⌉₊:ℝ)/(H:ℝ) ≤ 2*(d:ℝ)^2*(Real.log R)^3 := by
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have rp := dp.trans_le dr
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have r1 : 1 ≤ R := d1.trans dr
  have Hpos := (sq_pos_of_pos (div_pos rp dp)).trans_le dur
  have time : R^2 ≤ (H:ℝ)*(d:ℝ)^2 := by rw [div_pow] at dur; exact (div_le_iff₀ (sq_pos_of_pos dp)).mp dur
  have K := Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg R) (pow_nonneg (by linarith : 0 ≤ Real.log R) 3))
  have size : 1 ≤ R^2*(Real.log R)^3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ r1) (one_le_pow₀ hlog)
  apply (div_le_iff₀ Hpos).mpr
  linarith [mul_le_mul_of_nonneg_right time (pow_nonneg (by linarith : 0 ≤ Real.log R) 3)]

/-- The numerical right side after combining (3.2), (4.2) and (4.3).
The route's reciprocal probability is represented by the factor gInv. -/
theorem monitor_mass_cost {c K C : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {d T m H : ℕ}, 25 ≤ d → ∀ (x : Space d) {s R gInv : ℝ},
      1 ≤ s → s ≤ R → (d:ℝ) ≤ R → 1 ≤ Real.log R → 1 ≤ gInv →
      (T:ℝ)+1 ≤ 2*s^2 → (m:ℝ) ≤ 41*s^2 → (R/d)^2 ≤ H →
      let u := c*(Real.log R)^3
      let b := 200*m*(1+(⌈R^2*(Real.log R)^3⌉₊:ℝ)/H+u)*(1+Real.log (2+volume.real (ball x (2*s))))
      let w := K*gInv*((T:ℝ)+1)*s^(C/(d:ℝ))
      2*Real.exp (5*Real.sqrt d)*(Real.exp 1*w*b+u+1) ≤
        A*Real.exp (5*Real.sqrt d)*gInv*s^(4+C/(d:ℝ))*((d:ℝ)*Real.log R)^6 := by
  have cpos : 0 < c := by linarith
  refine ⟨2*(82000*Real.exp 1*K*(3+c)+c+1),by positivity,?_⟩
  intro d T m H hd x s R gInv hs upper dr hlog hg ht hm dur u b w
  have dp : 0 < d := by omega
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast dp
  have sp : 0 < s := by linarith
  have cp : 0 ≤ c := by linarith
  let v := (d:ℝ)*Real.log R
  have v1 : 1 ≤ v := one_le_mul_of_one_le_of_one_le d1 hlog
  have vp : 0 ≤ v := by linarith
  have lp : 0 ≤ Real.log R := by linarith
  have logv : Real.log R ≤ v := le_mul_of_one_le_left lp d1
  have lv := pow_le_pow_left₀ lp logv 3
  have ubd : u ≤ c*v^3 := mul_le_mul_of_nonneg_left lv cp
  have budget := monitor_spend_ratio dp dr hlog dur
  have d23 := pow_le_pow_right₀ d1 (by decide : 2 ≤ 3)
  have prod : (d:ℝ)^2*(Real.log R)^3 ≤ v^3 := by
    dsimp [v]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right d23 (pow_nonneg lp _)
  have spend : 1+(⌈R^2*(Real.log R)^3⌉₊:ℝ)/H+u ≤ (3+c)*v^3 := by
    linarith [one_le_pow₀ v1 (n:=3)]
  have logs := (monitor_log_volume hd x sp upper hlog).trans_eq (show 5*d*Real.log R = 5*v by dsimp [v]; ring)
  have logp : 0 ≤ 1+Real.log (2+volume.real (ball x (2*s))) := by
    linarith [Real.log_nonneg (show 1 ≤ 2+volume.real (ball x (2*s)) by linarith [measureReal_nonneg (μ:=volume) (s:=ball x (2*s))])]
  have bnd : b ≤ 41000*(3+c)*s^2*v^4 := by
    have m' := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 200)
    have cost := mul_le_mul m' spend (by dsimp [u]; positivity) (by positivity)
    exact (mul_le_mul cost logs logp (by positivity)).trans_eq (by ring)
  have powp : 1 ≤ s^(C/(d:ℝ)) := Real.one_le_rpow hs (div_nonneg hC (Nat.cast_nonneg _))
  have gpos : 0 ≤ gInv := by linarith
  have wp : 0 ≤ w := by dsimp [w]; positivity
  have wt : w ≤ K*gInv*(2*s^2)*s^(C/(d:ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (mul_nonneg hK gpos)) (by positivity)
  have vol := mul_le_mul wt bnd (by dsimp [b,u]; positivity) (by positivity)
  let Z := gInv*s^(4+C/(d:ℝ))*v^6
  have rad : s^(4+C/(d:ℝ)) = s^4*s^(C/(d:ℝ)) := by
    rw [Real.rpow_add sp,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
  have subsid : 1 ≤ gInv*s^(4+C/(d:ℝ)) := by rw [rad]; exact one_le_mul_of_one_le_of_one_le hg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) powp)
  have vz : v^6 ≤ Z := le_mul_of_one_le_left (pow_nonneg vp 6) subsid
  have vz3 := (pow_le_pow_right₀ v1 (by decide : 3 ≤ 6)).trans vz
  have vz4 := pow_le_pow_right₀ v1 (by decide : 4 ≤ 6)
  have main : w*b ≤ 82000*K*(3+c)*Z := by
    change w*b ≤ 82000*K*(3+c)*(gInv*s^(4+C/(d:ℝ))*v^6)
    rw [rad]
    apply vol.trans
    calc
      _ = (82000*K*(3+c)*(gInv*(s^4*s^(C/(d:ℝ)))))*v^4 := by ring
      _ ≤ (82000*K*(3+c)*(gInv*(s^4*s^(C/(d:ℝ)))))*v^6 :=
        mul_le_mul_of_nonneg_left vz4 (by positivity)
      _ = _ := by ring
  have low : u+1 ≤ (c+1)*Z := by linarith [mul_le_mul_of_nonneg_left vz3 cp,(one_le_pow₀ v1 (n:=6)).trans vz]
  have combine : Real.exp 1*w*b+u+1 ≤ (82000*Real.exp 1*K*(3+c)+c+1)*Z := by
    linarith [mul_le_mul_of_nonneg_left main (Real.exp_pos 1).le]
  exact (mul_le_mul_of_nonneg_left combine (by positivity : 0 ≤ 2*Real.exp (5*Real.sqrt d))).trans_eq (by dsimp [Z,v]; ring)

end Capacity.Paper62
