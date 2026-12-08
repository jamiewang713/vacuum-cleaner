import Capacity.LocalAnnularPlacement

/-! On r >= exp(d^5), the complete local annular placement failure is at
most exp(-d^3), with explicit dimension thresholds depending only on the
fixed input constants. No macroscopic route probability is assumed. -/

noncomputable section
open MeasureTheory Set
namespace Capacity.Parameters
universe u

def placementCoefficient (Cb Cc varianceHi C : ℝ) : ℝ :=
  420 * varianceHi + 3 * Cb + Cc + C + 1

/-- Fixed approximation constants and the dimension-dependent spatial H1
constant have separate budgets. The latter may grow as exp(d^2). -/
structure PlacementBudget (d : ℕ) (Cb Cc varianceHi C : ℝ) : Prop where
  base : 24 * placementCoefficient Cb Cc varianceHi 0 ≤ (d : ℝ)
  spatial : C ≤ Real.exp ((d : ℝ) ^ 2)

theorem dim_le_exp_dim_sq (d : ℕ) : (d : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) := by
  nlinarith [Real.add_one_le_exp ((d : ℝ) ^ 2), sq_nonneg ((d : ℝ) - 1 / 2)]

/-- Compatibility with the former, unnecessarily restrictive linear budget. -/
theorem PlacementBudget.of_linear {d : ℕ} {Cb Cc varianceHi C : ℝ}
    (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc) (hv : 0 ≤ varianceHi) (hC : 0 ≤ C)
    (h : 24 * placementCoefficient Cb Cc varianceHi C ≤ (d : ℝ)) :
    PlacementBudget d Cb Cc varianceHi C := by
  constructor
  · unfold placementCoefficient at h ⊢
    linarith
  · have hc : C ≤ (d : ℝ) := by unfold placementCoefficient at h; linarith
    exact hc.trans (dim_le_exp_dim_sq d)

theorem PlacementBudget.coefficient_mul_dim_cube_le
    {d : ℕ} {Cb Cc varianceHi C : ℝ} (h : PlacementBudget d Cb Cc varianceHi C)
    (hd : 1000 ≤ d) :
    placementCoefficient Cb Cc varianceHi C * (d : ℝ) ^ 3 ≤
      Real.exp (2 * (d : ℝ) ^ 2) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : placementCoefficient Cb Cc varianceHi C ≤
      (d : ℝ) / 24 + Real.exp ((d : ℝ) ^ 2) := by
    have hb := h.base
    have hc := h.spatial
    unfold placementCoefficient at hb ⊢
    linarith
  have hdexp := dim_le_exp_dim_sq d
  have hcoef : placementCoefficient Cb Cc varianceHi C ≤
      2 * Real.exp ((d : ℝ) ^ 2) := by linarith [Real.exp_pos ((d : ℝ) ^ 2)]
  have hpoly : 2 * (d : ℝ) ^ 3 ≤ Real.exp ((d : ℝ) ^ 2) := by
    have he := Real.pow_div_factorial_le_exp ((d : ℝ) ^ 2) (by positivity) 2
    norm_num at he
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ d by linarith)
      (show 0 ≤ (d : ℝ) ^ 3 by positivity)]
  calc
    _ ≤ (2 * Real.exp ((d : ℝ) ^ 2)) * (d : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = Real.exp ((d : ℝ) ^ 2) * (2 * (d : ℝ) ^ 3) := by ring
    _ ≤ Real.exp ((d : ℝ) ^ 2) * Real.exp ((d : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 800000 in
theorem localPlacementError_le_exp_neg_dim_cube {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) {Cb cb Cc cc varianceHi C : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc)
    (hv : 0 ≤ varianceHi) (hC : 0 ≤ C)
    (hdb : 288 / cb ≤ (d : ℝ)) (hdc : 288 / cc ≤ (d : ℝ))
    (hdM : PlacementBudget d Cb Cc varianceHi C) :
    p.localPlacementError Cb cb Cc cc varianceHi C ≤ Real.exp (-(d : ℝ) ^ 3) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr : 0 < p.r := zero_lt_one.trans_le hr1
  have hL1 := (p.admissible_scale_bounds hp).2.1
  have hL : 0 < p.L := zero_lt_one.trans_le hL1
  have hlr := Real.log_le_log (Real.exp_pos _) hscale
  rw [Real.log_exp] at hlr
  have hlogL : (d : ℝ) ^ 4 / 2 ≤ Real.log p.L := by
    rw [L, Real.log_rpow hr]
    have h := mul_le_mul_of_nonneg_left hlr (show 0 ≤ 1 / (2 * (d : ℝ)) by positivity)
    have he : 1 / (2 * (d : ℝ)) * (d : ℝ) ^ 5 = (d : ℝ) ^ 4 / 2 := by field_simp
    rwa [he] at h
  have hlogL0 : 0 ≤ Real.log p.L := Real.log_nonneg hL1
  have hd14 : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hd1 (show 1 ≤ 4 by decide)
  have hd13 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hd1 (show 1 ≤ 3 by decide)
  have hd45 : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 5 := pow_le_pow_right₀ hd1 (by decide)
  let δ := Real.exp (-(d : ℝ) ^ 4 / 2)
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have hLpow : p.L ^ (-5 / 3 : ℝ) ≤ δ := by
    rw [Real.rpow_def_of_pos hL]
    apply Real.exp_le_exp.mpr
    nlinarith [show 0 ≤ (d : ℝ) ^ 4 by positivity]
  have hgauss (c : ℝ) (hc : 0 < c) (hcD : 288 / c ≤ (d : ℝ)) :
      Real.exp (-(c / 72) * Real.log p.L ^ 2) ≤ δ := by
    have hcd := (div_le_iff₀ hc).mp hcD
    have hc4 : 144 ≤ c * (d : ℝ) ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hd14 hc.le]
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (d : ℝ) ^ 4 / 2) hlogL 2
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs hc.le,
      mul_le_mul_of_nonneg_right hc4 (show 0 ≤ (d : ℝ) ^ 4 by positivity)]
  have hcbL : Real.exp (-(cb / 36) * Real.log p.L ^ 2) ≤ δ := by
    apply le_trans _ (hgauss cb hcb hdb)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hcb.le (sq_nonneg (Real.log p.L))]
  have hccL := hgauss cc hcc hdc
  have hrhalf : p.r ^ (-1 / 2 : ℝ) ≤ δ := by
    rw [Real.rpow_def_of_pos hr]
    exact Real.exp_le_exp.mpr (by linarith)
  have hrinv : 1 / p.r ≤ δ := by
    calc
      _ = p.r ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ p.r ^ (-1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      _ ≤ _ := hrhalf
  have hrH1 : p.r ^ (-(d : ℝ) / 8) ≤ δ := by
    apply le_trans _ hrhalf
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hcbR : Real.exp (-cb * Real.log p.r ^ 2) ≤ δ := by
    have hLr : p.L ≤ p.r := by linarith [p.four_mul_L_le_r hp]
    have hlog := Real.log_le_log hL hLr
    have hs := pow_le_pow_left₀ hlogL0 hlog 2
    apply le_trans _ hcbL
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hs hcb.le,
      mul_nonneg hcb.le (sq_nonneg (Real.log p.L))]
  have herror : p.localPlacementError Cb cb Cc cc varianceHi C ≤
      (420 * varianceHi * (d : ℝ) ^ 3 + (3 * Cb + Cc + C + 1)) * δ := by
    unfold localPlacementError shortJumpError
    have hi := mul_le_mul_of_nonneg_left hLpow (show 0 ≤ 16 * varianceHi * (d : ℝ) by positivity)
    have hj := mul_le_mul_of_nonneg_left hLpow (show 0 ≤ 400 * varianceHi * (d : ℝ) ^ 3 by positivity)
    have hb := mul_le_mul_of_nonneg_left hcbL hCb
    have hc := mul_le_mul_of_nonneg_left hccL hCc
    have hu := mul_le_mul_of_nonneg_left hrH1 hC
    have hl := mul_le_mul_of_nonneg_left hrhalf (show 0 ≤ 4 * varianceHi * (d : ℝ) by positivity)
    have hbr := mul_le_mul_of_nonneg_left hcbR hCb
    have hdim := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd13 hv) hδ
    have hall := add_le_add (add_le_add (add_le_add (add_le_add hi hb) hu)
      (add_le_add (add_le_add (add_le_add hj hb) hrinv) hc)) (add_le_add hl hbr)
    apply hall.trans
    nlinarith only [hdim]
  have hM : 0 ≤ placementCoefficient Cb Cc varianceHi C := by unfold placementCoefficient; positivity
  have hpoly : 420 * varianceHi * (d : ℝ) ^ 3 + (3 * Cb + Cc + C + 1) ≤
      placementCoefficient Cb Cc varianceHi C * (d : ℝ) ^ 3 := by
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
    have h := mul_le_mul_of_nonneg_left hd3 (show 0 ≤ 3 * Cb + Cc + C + 1 by positivity)
    unfold placementCoefficient
    nlinarith only [h]
  have hMexp := hdM.coefficient_mul_dim_cube_le hd
  calc
    _ ≤ (420 * varianceHi * (d : ℝ) ^ 3 + (3 * Cb + Cc + C + 1)) * δ := herror
    _ ≤ Real.exp (2 * (d : ℝ) ^ 2) * δ := mul_le_mul_of_nonneg_right (hpoly.trans hMexp) hδ
    _ = Real.exp (2 * (d : ℝ) ^ 2 - (d : ℝ) ^ 4 / 2) := by dsimp [δ]; rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hd23 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := pow_le_pow_right₀ hd1 (by decide)
      nlinarith [mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ d by linarith)
        (show 0 ≤ (d : ℝ) ^ 3 by positivity)]

theorem poisson_local_annular_placement_strong_scale
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    {Cb cb Cc cc varianceLo varianceHi C : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc) (hvHi : 0 ≤ varianceHi)
    (hdb : 288 / cb ≤ (d : ℝ)) (hdc : 288 / cc ≤ (d : ℝ))
    (hdM : PlacementBudget d Cb Cc varianceHi C)
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (hC : 0 ≤ C) (hH1 : H1 (poissonGreedyLaw μ config) p.T C)
    (start : Space d) (A : Set (Space d)) (hstart : start ∈ A ∩ p.localBall)
    (hA : A ⊆ p.enlargedBall) (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {J : ℕ} (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) (hJT : (J : ℝ) < p.T) :
    μ.real {ω | greedyPath (config ω).1 start ∉ p.localAnnularPlacementEvent A J} ≤
      Real.exp (-(d : ℝ) ^ 3) := by
  have hdim : 48 / cc ≤ (d : ℝ) :=
    (div_le_div_of_nonneg_right (by norm_num : (48 : ℝ) ≤ 288) hcc.le).trans hdc
  exact (p.poisson_local_annular_placement_failure hProcess hp hd ha hCb hcb.le hCc hcc hvHi
    hdim hBrownian hConcat hC hH1 start A hstart hA hn hJ hJT).trans
      (p.localPlacementError_le_exp_neg_dim_cube hp hd hscale hCb hcb hCc hcc hvHi hC hdb hdc hdM)

end Capacity.Parameters
