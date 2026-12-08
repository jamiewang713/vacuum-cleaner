import Paper62.RelaxedEarlyHit

/-! The short-lag failure tends to zero uniformly over all relaxed histories. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Classical Topology
namespace Capacity.Paper62

theorem capped_early_returns.{u} {h η : ℝ} (hh : 0 < h) (gap : 6*h < Real.log 1.02) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (F : Set (Space d)), MeasurableSet F → ∀ (w : Space d), w∉F →
      let s := Real.exp (h*d)
      let a := unitVolumeRadius d
      let t := (((d^100:ℕ):ℝ)+1)*(1.05*a)
      (t+2*(1.02*a)≤s → s^6<(1.02:ℝ)^d → ∀ x∉F, volume (ball x (1.05*a) ∩ (F ∩ ball w t))
        ≤ENNReal.ofReal ((1+s^6)*(1.05*Real.sqrt 3/2)^d)) →
      poissonGreedyLaw μ cfg w {Y | ∃ j < d^100, Y (j+1) ∈ F} ≤ ENNReal.ofReal η := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.96) (by norm_num : (0.96:ℝ)<1)
  filter_upwards [eventually_ge_atTop 1,
    eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr hh) (by norm_num : (0:ℝ)<6) 101,
    eventually_scaled_polynomial_le (by norm_num : (1:ℝ)<1.01) (by norm_num : (0:ℝ)<2) 100,
    eventually_scaled_polynomial_le (by norm_num : (1:ℝ)<1.05) (by norm_num : (0:ℝ)<2) 1,
    lim.eventually_lt_const (by linarith : 0 < η/2)] with d hd room poly grow final
  intro Ω _ μ cfg hp F mF w out _ _ _ overlap
  let a := unitVolumeRadius d
  let s := Real.exp (h*d)
  let m := d^100
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < a := unitVolumeRadius_pos d
  have ad : a ≤ d := by
    have upper := normalized_ball_radius_upper hd ha (volume_ball_unitVolumeRadius hd 0)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d),sq_nonneg (Real.sqrt d-1)]
  have mr : (m:ℝ) = (d:ℝ)^100 := by simp [m]
  have m1 : 1 ≤ (m:ℝ) := mr ▸ one_le_pow₀ dp
  have space : ((m:ℝ)+1)*(1.05*a)+2*(1.02*a) ≤ s := by
    rw [← Real.exp_nat_mul,mul_comm (d:ℝ) h,pow_succ] at room
    rw [← mr] at room
    change _ ≤ Real.exp (h*d)
    nlinarith only [room,ha,ad,mul_le_mul_of_nonneg_left ad (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right m1 (Nat.cast_nonneg (α:=ℝ) d)]
  have small : s^6 < (1.02:ℝ)^d := by
    change (Real.exp (h*d))^6 < _
    rw [← Real.exp_nat_mul,show (6:ℕ)*(h*(d:ℝ))=(d:ℝ)*(6*h) by push_cast; ring,Real.exp_nat_mul]
    apply pow_lt_pow_left₀ _ (Real.exp_pos _).le (by omega)
    exact (Real.exp_lt_exp.mpr gap).trans_eq (Real.exp_log (by norm_num))
  have hroot : Real.sqrt 3 ≤ 1.74 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sq_nonneg (Real.sqrt 3-1.74)]
  rw [← mr] at poly
  have short : (m:ℝ)*(Real.sqrt 3/2)^d ≤ 1/2 := by
    have b := mul_le_mul_of_nonneg_right poly (pow_nonneg (by positivity : 0 ≤ Real.sqrt 3/2) d)
    rw [← mul_pow] at b
    have z := pow_le_pow_left₀ (by positivity : 0 ≤ (1.01:ℝ)*(Real.sqrt 3/2)) (show 1.01*(Real.sqrt 3/2) ≤ 1 by linarith) d
    rw [one_pow] at z
    linarith
  apply (capped_early_hit_bound hp hd F mF w out m (overlap space small) short).trans
  have base : 1 ≤ (1.02:ℝ)^d := one_le_pow₀ (by norm_num)
  have cap : (m:ℝ)*((1+s^6)*(1.05*Real.sqrt 3/2)^d) ≤ (0.96:ℝ)^d := by
    have first := mul_le_mul_of_nonneg_left (show 1+s^6 ≤ 2*1.02^d by linarith) (Nat.cast_nonneg (α:=ℝ) m)
    have second := mul_le_mul_of_nonneg_right poly (pow_nonneg (by norm_num : (0:ℝ)≤1.02) d)
    calc
      _ ≤ (1.01^d*1.02^d)*(1.05*Real.sqrt 3/2)^d := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [first,second]
      _ = ((1.01:ℝ)*1.02*(1.05*Real.sqrt 3/2))^d := by rw [mul_pow,mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have e : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  have g : Real.exp (-(1.05:ℝ)^d/2) ≤ (1/2:ℝ)^d := by
    apply (Real.exp_le_exp.mpr (show -(1.05:ℝ)^d/2 ≤ d*(-1:ℝ) by rw [pow_one] at grow; linarith)).trans
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le e _
  have big : (m:ℝ)*Real.exp (-(1.05:ℝ)^d/2) ≤ (0.96:ℝ)^d := by
    apply (mul_le_mul (show (m:ℝ) ≤ 1.01^d by linarith) g (Real.exp_pos _).le (by positivity)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [← ENNReal.ofReal_natCast m,← ENNReal.ofReal_mul (Nat.cast_nonneg m),← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [cap,big,final]

theorem relaxed_early_returns.{u} {h η : ℝ} (hh : 0 < h) (gap : 6*h < Real.log 1.02) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (W : Path d) (n : ℕ) (w : Space d), w ∉ openSearchHistory W n →
      protectedMass univ (freeQuery W) n (ball w (Real.exp (h*d))) ≤ ENNReal.ofReal ((Real.exp (h*d))^6) →
      poissonGreedyLaw μ cfg w {Y | ∃ j < d^100, Y (j+1) ∈ openSearchHistory W n} ≤ ENNReal.ofReal η := by
  filter_upwards [capped_early_returns.{u} hh gap hη,eventually_ge_atTop 1] with d run hd
  intro Ω _ μ cfg hp W n w out relaxed
  exact run hp _ ((measurableSet_openSearchHistory n).preimage (measurable_const.prodMk measurable_id)) w out
    (fun room small x hx => relaxed_capped_overlap hd W n w x room small relaxed hx)

end Capacity.Paper62
