import Capacity.BufferedAvoidance
import Capacity.JumpComparisonScales
import Capacity.Scales

/-! Numerical and geometric conditions for remote-history growth estimates.
These bounds use the original admissible scales; no stronger scale or growth premise is used. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Parameters

theorem remote_growth_radius_bounds {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) :
    Real.sqrt d ≤ p.L ∧ 6 * p.L ≤ p.r / 8 ∧ 6 * p.L ≤ p.r ^ (1 / 4 : ℝ) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr : 0 < p.r := zero_lt_one.trans_le hr1
  have hrlarge : 2304 ≤ p.r := by
    have he := Real.add_one_le_exp ((d : ℝ) ^ 2)
    nlinarith [hp.2.2.1]
  have hdimL : (d : ℝ) ≤ p.L := by
    have hL := p.hundred_dim_cube_le_L hp hd
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) - 1 by linarith)
      (show 0 ≤ (d : ℝ) ^ 2 + d by positivity)]
  have hrootD : Real.sqrt d ≤ (d : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hrootL : Real.sqrt d ≤ p.L := hrootD.trans hdimL
  have hLsmall : p.L ≤ p.r ^ (1 / 8 : ℝ) := by
    unfold L
    apply Real.rpow_le_rpow_of_exponent_le hr1
    apply (div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mpr
    linarith
  have hLsqrt : p.L ≤ Real.sqrt p.r := by
    apply hLsmall.trans
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hsqrt := Real.sq_sqrt hr.le
  have hsqrt48 : 48 ≤ Real.sqrt p.r := by nlinarith [Real.sqrt_nonneg p.r]
  have heighth : 6 ≤ p.r ^ (1 / 8 : ℝ) := by
    have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hp.2.2.1
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.exp_mul] at hpow
    have he := (Real.add_one_le_exp ((d : ℝ) ^ 2 * (1 / 8))).trans hpow
    nlinarith
  have hprod : p.r ^ (1 / 8 : ℝ) * p.r ^ (1 / 8 : ℝ) = p.r ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hr]
    norm_num
  refine ⟨hrootL, ?_, ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ Real.sqrt p.r - 48 by linarith) (Real.sqrt_nonneg p.r)]
  · calc
      _ ≤ 6 * p.r ^ (1 / 8 : ℝ) := by gcongr
      _ ≤ p.r ^ (1 / 8 : ℝ) * p.r ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right heighth (by positivity)
      _ = _ := hprod

theorem remote_growth_early_radius {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) {n : ℕ} (hn : (n : ℝ) ≤ p.r ^ 2) :
    p.L + 2 * (n : ℝ) ^ (4 * p.xi) + 3 * Real.sqrt d ≤ 6 * p.L := by
  have hr1 := (p.admissible_scale_bounds hp).1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hpow : (n : ℝ) ^ (4 * p.xi) ≤ p.L := by
    calc
      _ ≤ (p.r ^ (2 : ℕ)) ^ (4 * p.xi) :=
        Real.rpow_le_rpow (by positivity) hn (by unfold xi; positivity)
      _ = p.L ^ (4 / 25 : ℝ) := clearance_at_r_squared hd0 (by linarith)
      _ ≤ p.L := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (p.admissible_scale_bounds hp).2.1 (by norm_num : (4 / 25 : ℝ) ≤ 1)
  have hroot := (p.remote_growth_radius_bounds hp hd).1
  linarith

theorem remote_growth_late_radius {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) {N : ℕ} (hN : p.r ^ 2 / 4 ≤ (N : ℝ)) :
    3 * p.L + 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * p.xi) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr4 : 4 ≤ p.r := by
    have he := Real.add_one_le_exp ((d : ℝ) ^ 2)
    nlinarith [hp.2.2.1]
  have hrN : p.r ≤ (N : ℝ) := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := hr1.trans hrN
  have hexp : (1 / 4 : ℝ) ≤ 1 / 2 - 4 * p.xi := by
    have hxi : p.xi ≤ (1 / 16 : ℝ) := by
      unfold xi
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨hsqrt, _, hL⟩ := p.remote_growth_radius_bounds hp hd
  calc
    _ ≤ 6 * p.L := by linarith
    _ ≤ p.r ^ (1 / 4 : ℝ) := hL
    _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) hrN (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 hexp

/-- Removing the radius-3r ball leaves the thickened remote set separated from every
starting point in the radius-2r ball. The thickening is retained. -/
theorem remote_thickening_separation {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) {u : Space d}
    (hu : u ∈ ball p.x (2 * p.r)) (B : Set (Space d))
    (hB : B ⊆ (ball p.x (3 * p.r))ᶜ) :
    ∀ z ∈ cthickening (Real.sqrt d) B, 2 * (p.r / 8) ≤ dist z u := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  obtain ⟨hrootL, hLr, _⟩ := p.remote_growth_radius_bounds hp hd
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  intro z hz
  have hzopen := cthickening_subset_thickening' (by positivity : 0 < 2 * Real.sqrt d)
    (by linarith : Real.sqrt d < 2 * Real.sqrt d) B hz
  obtain ⟨b, hb, hzb⟩ := (mem_thickening_iff_exists_edist_lt B z).mp hzopen
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * Real.sqrt d)] at hzb
  have hbx : 3 * p.r ≤ dist b p.x := le_of_not_gt (hB hb)
  have hux : dist u p.x < 2 * p.r := mem_ball.mp hu
  have hbu := dist_triangle b u p.x
  have hbzu := dist_triangle b z u
  rw [dist_comm b z] at hbzu
  linarith

end Capacity.Parameters
