import Capacity.CommonCleanerRoute

/-! Uniform absorption of the three unconditional errors in the common route.
The dimension threshold depends only on the two comparison constants and the
fixed variance interval. -/

noncomputable section
open MeasureTheory Set
namespace Capacity
universe u

theorem route_locality_polynomial_error {d : ℕ} (hd : 4 ≤ d) {r v : ℝ}
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ r) (hcoef : 4 * v ≤ Real.exp (d : ℝ)) :
    4 * v * (d : ℝ) * r ^ (-1 / 2 : ℝ) ≤ Real.exp (-(d : ℝ) ^ 3) := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hr : 0 < r := (Real.exp_pos _).trans_le hscale
  have hl := Real.log_le_log (Real.exp_pos _) hscale
  rw [Real.log_exp] at hl
  have hpow : r ^ (-1 / 2 : ℝ) ≤ Real.exp (-(d : ℝ) ^ 5 / 2) := by
    rw [Real.rpow_def_of_pos hr]
    apply Real.exp_le_exp.mpr
    linarith
  have hdexp : (d : ℝ) ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hcoef' : 4 * v * (d : ℝ) ≤ Real.exp (2 * (d : ℝ)) := by
    calc
      _ ≤ Real.exp (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ Real.exp (d : ℝ) * Real.exp (d : ℝ) :=
        mul_le_mul_of_nonneg_left hdexp (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hd13 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hd1 (show 1 ≤ 3 by decide)
  have hd35 : 8 * (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 5 := by
    have hsq : (8 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ (d : ℝ) ^ 3 by positivity)]
  calc
    _ ≤ Real.exp (2 * (d : ℝ)) * r ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef' (Real.rpow_nonneg hr.le _)
    _ ≤ Real.exp (2 * (d : ℝ)) * Real.exp (-(d : ℝ) ^ 5 / 2) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (2 * (d : ℝ) - (d : ℝ) ^ 5 / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem common_route_error_absorption {d : ℕ} {C : ℝ} (hd : 1 ≤ d)
    (hC : C + 10 ≤ (d : ℝ)) :
    3 * Real.exp (-(d : ℝ) ^ 3) ≤ Real.exp (-C * (d : ℝ) ^ 2) / 8 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have hpower : -(d : ℝ) ^ 3 ≤ -C * (d : ℝ) ^ 2 - 10 := by
    nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (d : ℝ))]
  have he : (24 : ℝ) ≤ Real.exp 10 := by
    have h := Real.pow_div_factorial_le_exp (10 : ℝ) (by norm_num) 2
    norm_num at h
    linarith
  have hinv : Real.exp (-(10 : ℝ)) ≤ 1 / 24 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  calc
    _ ≤ 3 * Real.exp (-C * (d : ℝ) ^ 2 - 10) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpower) (by norm_num)
    _ = 3 * Real.exp (-C * (d : ℝ) ^ 2) * Real.exp (-(10 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 3 * Real.exp (-C * (d : ℝ) ^ 2) * (1 / 24) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

def commonRouteDimension (Cb cb Cc cc varianceLo varianceHi : ℝ) : ℕ :=
  max (cleanerRouteDimension Cb cb varianceLo varianceHi)
    (max ⌈Real.log (4 * varianceHi)⌉₊ (max ⌈Real.log Cc⌉₊
      (max ⌈2 / cc⌉₊ ⌈brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) + 10⌉₊)))

theorem poisson_common_cleaner_route_uniform
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales)
    {Cb cb Cc cc varianceLo varianceHi : ℝ}
    (hCb : 0 < Cb) (hcb : 0 < cb) (hCc : 0 < Cc) (hcc : 0 < cc)
    (hvLo : 0 < varianceLo) (hvLH : varianceLo ≤ varianceHi)
    (hd : commonRouteDimension Cb cb Cc cc varianceLo varianceHi ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (start : Space d) (hstart : start ∈ Metric.ball p.x (5 * p.r / 4)) :
    Real.exp (-brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) * (d : ℝ) ^ 2) / 8 ≤
      (poissonGreedyLaw μ config start).real
        (commonCleanerRoute p.x p.r p.R p.localExitTime ⌊2 * p.R ^ 2⌋₊) := by
  have hdclean : cleanerRouteDimension Cb cb varianceLo varianceHi ≤ d := (le_max_left _ _).trans hd
  have hdroute : brownianRouteDimension (Real.sqrt varianceLo) (Real.sqrt varianceHi) ≤ d :=
    (le_max_left _ _).trans hdclean
  have hdlarge : 3000000 ≤ d := (le_max_left _ _).trans hdroute
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hvHi : 0 < varianceHi := hvLo.trans_le hvLH
  have hcenter : ‖p.x‖ ≤ p.R := by
    have hx := hp.2.2.2.2
    change dist p.x 0 < (1 - 1 / (d : ℝ)) * p.R at hx
    simp only [dist_zero_right] at hx
    have hR0 : 0 ≤ p.R := by unfold Parameters.R; positivity
    have hin : (1 - 1 / (d : ℝ)) * p.R ≤ p.R := by
      nlinarith [mul_nonneg (show 0 ≤ 1 / (d : ℝ) by positivity) hR0]
    exact hx.le.trans hin
  have hraw := poisson_common_cleaner_route_raw hProcess p hp hCb hcb hCc.le hvLo hvHi.le
    hdclean hscale hBrownian hConcat start hstart hcenter
  have hdlogv : ⌈Real.log (4 * varianceHi)⌉₊ ≤ d := by unfold commonRouteDimension at hd; omega
  have hdlogc : ⌈Real.log Cc⌉₊ ≤ d := by unfold commonRouteDimension at hd; omega
  have hdcc : ⌈2 / cc⌉₊ ≤ d := by unfold commonRouteDimension at hd; omega
  have hdcost : ⌈brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) + 10⌉₊ ≤ d := by
    unfold commonRouteDimension at hd; omega
  have hdlogb : ⌈Real.log Cb⌉₊ ≤ d := by unfold cleanerRouteDimension at hdclean; omega
  have hdcb : ⌈2 / cb⌉₊ ≤ d := by unfold cleanerRouteDimension at hdclean; omega
  have hExp (a : ℝ) (ha : 0 < a) (hceil : ⌈Real.log a⌉₊ ≤ d) : a ≤ Real.exp (d : ℝ) := by
    have hl : Real.log a ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    simpa only [Real.exp_log ha] using Real.exp_le_exp.mpr hl
  have hProd (c : ℝ) (hc : 0 < c) (hceil : ⌈2 / c⌉₊ ≤ d) : 2 ≤ c * (d : ℝ) := by
    have hl : 2 / c ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hm := (div_le_iff₀ hc).mp hl
    linarith
  have hpoly := route_locality_polynomial_error (by omega : 4 ≤ d) hscale
    (hExp (4 * varianceHi) (by positivity) hdlogv)
  have hb := log_square_error_strong_scale (by omega : 1 ≤ d) hscale le_rfl
    (hExp Cb hCb hdlogb) hcb (hProd cb hcb hdcb)
  have hc := log_square_error_strong_scale (by omega : 1 ≤ d) hscale
    (p.localExitTime_bounds hp).2.1 (hExp Cc hCc hdlogc) hcc (hProd cc hcc hdcc)
  have hcost : brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) + 10 ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hdcost)
  have habs := common_route_error_absorption (by omega : 1 ≤ d) hcost
  linarith

end Capacity
