import Paper62.MonitorSpendCost
import Paper62.LargeRouteScales

/-! Absorption of the two right sides of (4.5) into the crossing thresholds. -/
noncomputable section
open Filter
namespace Capacity.Paper62

/-- The small family takes B and C₀ equal to zero. The large family pays
both exponents by taking its lower radius cutoff after those exponents. -/
theorem monitor_below_crossing_threshold {A C B C₀ α h η : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hh : 0 < h) (gap : B+C₀+6*α < h) :
    ∀ᶠ d : ℕ in atTop, ∀ {s R : ℝ}, Real.exp (h*d) ≤ s → 0 ≤ Real.log R → Real.log R ≤ Real.exp (α*d) →
      A*Real.exp (5*Real.sqrt d)*Real.exp (B*d)*s^(4+C/(d:ℝ))*((d:ℝ)*Real.log R)^6 <
        η*Real.exp (-C₀*d)*s^6 := by
  let t := (h-(B+C₀+6*α))/3
  have tp : 0 < t := by dsimp [t]; linarith
  have poly := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 6 (Real.one_lt_exp_iff.mpr tp)).bound
    (show 0 < η/A by positivity)
  have dtop := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [poly,dtop.eventually_ge_atTop C,dtop.eventually_ge_atTop (25/t^2),eventually_ge_atTop 1]
    with d poly dc dl hd
  intro s R hlo lpos lbound
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have sp := (Real.exp_pos _).trans_le hlo
  have s1 : 1 ≤ s := (Real.one_le_exp (mul_nonneg hh.le dp.le)).trans hlo
  have pow : s^(4+C/(d:ℝ)) ≤ s^5 := by
    have e : 4+C/(d:ℝ) ≤ (5:ℕ) := by have u := (div_le_one dp).mpr dc; norm_num; linarith
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le s1 e
  have pol : A*(d:ℝ)^6 ≤ η*Real.exp (t*d) := by
    rw [mul_comm t,Real.exp_nat_mul]
    change ‖(d:ℝ)^6‖ ≤ η/A*‖Real.exp t^d‖ at poly
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div] at poly
    linarith [(le_div_iff₀ hA).mp poly]
  have root : 5*Real.sqrt d ≤ t*d := by
    have ds : 25 ≤ d*t^2 := (div_le_iff₀ (sq_pos_of_pos tp)).mp dl
    have hs : Real.sqrt d ≤ t*d/5 := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_right ds dp.le]⟩
    linarith
  have logs : (Real.log R)^6 ≤ Real.exp (6*α*d) := by
    have p := pow_le_pow_left₀ lpos lbound 6
    rw [← Real.exp_nat_mul] at p
    exact p.trans_eq (by congr 1; push_cast; ring)
  have cmp : A*(d:ℝ)^6*Real.exp (5*Real.sqrt d)*Real.exp (B*d)*(Real.log R)^6 ≤
      η*Real.exp (t*d)*Real.exp (t*d)*Real.exp (B*d)*Real.exp (6*α*d) := by
    gcongr
  have strict : η*Real.exp (t*d)*Real.exp (t*d)*Real.exp (B*d)*Real.exp (6*α*d) < η*Real.exp (-C₀*d)*s := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hlo (mul_nonneg hη.le (Real.exp_pos _).le))
    simp only [mul_assoc,← Real.exp_add]
    apply mul_lt_mul_of_pos_left _ hη
    apply Real.exp_lt_exp.mpr
    have order : t+t+B+6*α < -C₀+h := by dsimp [t]; linarith
    linarith only [mul_lt_mul_of_pos_right order dp]
  calc
    _ = (A*(d:ℝ)^6*Real.exp (5*Real.sqrt d)*Real.exp (B*d)*(Real.log R)^6)*s^(4+C/(d:ℝ)) := by ring
    _ ≤ (η*Real.exp (t*d)*Real.exp (t*d)*Real.exp (B*d)*Real.exp (6*α*d))*s^5 := mul_le_mul cmp pow (Real.rpow_nonneg sp.le _) (by positivity)
    _ < (η*Real.exp (-C₀*d)*s)*s^5 := mul_lt_mul_of_pos_right strict (pow_pos sp _)
    _ = _ := by ring

end Capacity.Paper62
