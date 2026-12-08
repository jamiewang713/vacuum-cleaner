import Capacity.OpportunityLocality

/-! The local-return conclusion needed from Lemma 6. The original active origins
lie in B(x,5r/2). A source escape, transferred with the stated concatenation
displacement after an entrance of at most r² steps, excludes this smaller ball
from time 41r² onward. Growing source clearance controls arbitrarily late times;
no bound comparing the global horizon to a power of r is imposed. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Capacity.Parameters

def countingLocalBall {d : ℕ} (p : Parameters d) : Set (Space d) := ball p.x (5 * p.r / 2)

theorem quarter_power_local_radius_ge_forty {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) : 40 ≤ p.r ^ (1 / 4 : ℝ) := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have h16 : Real.exp 16 ≤ p.r :=
    (Real.exp_le_exp.mpr (by nlinarith : (16 : ℝ) ≤ (d : ℝ) ^ 2)).trans hp.2.2.1
  have hpow := Real.rpow_le_rpow (Real.exp_pos 16).le h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.exp_mul] at hpow
  norm_num at hpow
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  linarith

theorem four_mul_L_le_r {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    4 * p.L ≤ p.r := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hr16 : 16 ≤ p.r := by
    have h := Real.add_one_le_exp ((d : ℝ) ^ 2)
    nlinarith [hp.2.2.1]
  have hL : p.L ≤ Real.sqrt p.r := by
    rw [L, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    apply (div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mpr
    linarith
  have hsq := Real.sq_sqrt (show 0 ≤ p.r by linarith)
  have hroot : 4 ≤ Real.sqrt p.r := by nlinarith [Real.sqrt_nonneg p.r]
  nlinarith

theorem local_cell_discovery_mem_countingLocalBall {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {k : GridIndex d} {w : Space d}
    (hlocal : (p.cell k ∩ ball p.x (2 * p.r)).Nonempty)
    (hw : w ∈ ball (p.gridCenter k) p.L) : w ∈ p.countingLocalBall := by
  obtain ⟨z, hzcell, hzx⟩ := hlocal
  have hzcenter : dist (p.gridCenter k) z ≤ p.L := by
    simpa only [dist_comm] using p.cell_dist_gridCenter_le_L hp hzcell
  have hwdist : dist w (p.gridCenter k) < p.L := hw
  have hzdist : dist z p.x < 2 * p.r := hzx
  have hscale := p.four_mul_L_le_r hp
  change dist w p.x < 5 * p.r / 2
  linarith [dist_triangle w (p.gridCenter k) p.x, dist_triangle (p.gridCenter k) z p.x]

private theorem two_three_quarters_le_quarter {t : ℝ} (ht : 0 ≤ t)
    (hroot : 8 ≤ t ^ (1 / 4 : ℝ)) : 2 * t ^ (3 / 4 : ℝ) ≤ t / 4 := by
  have hid : t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) = t := by
    rw [← Real.rpow_add' ht (by norm_num : (1 / 4 : ℝ) + 3 / 4 ≠ 0)]
    norm_num
  have h := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg ht (3 / 4 : ℝ))
  rw [hid] at h
  linarith

private theorem small_clearance_error {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hroot : 40 ≤ r ^ (1 / 4 : ℝ)) (htop : t ≤ 8 * r) :
    2 * t ^ (3 / 4 : ℝ) ≤ r / 4 := by
  have h8 : (8 : ℝ) ^ (3 / 4 : ℝ) ≤ 5 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num : (0 : ℝ) ≤ 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  have hpow := Real.rpow_le_rpow ht htop (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hr] at hpow
  have hid : r ^ (1 / 4 : ℝ) * r ^ (3 / 4 : ℝ) = r := by
    rw [← Real.rpow_add' hr (by norm_num : (1 / 4 : ℝ) + 3 / 4 ≠ 0)]
    norm_num
  have hmain := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hr (3 / 4 : ℝ))
  rw [hid] at hmain
  have hsmall := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hr (3 / 4 : ℝ))
  linarith

theorem coupled_point_not_countingLocalBall {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {u v w : Space d} {t : ℝ} (ht : 0 ≤ t)
    (hw : w ∈ p.countingLocalBall) (hv : v ∉ p.enlargedBall)
    (hclear : t < dist v w) (herr : dist u v ≤ p.L + 2 * t ^ (3 / 4 : ℝ)) :
    u ∉ p.countingLocalBall := by
  have hr : 0 ≤ p.r := (p.admissible_scale_bounds hp).1.trans' (by norm_num)
  have hroot := p.quarter_power_local_radius_ge_forty hp
  have hL := p.four_mul_L_le_r hp
  change dist w p.x < 5 * p.r / 2 at hw
  change ¬ dist v p.x < 3 * p.r at hv
  change ¬ dist u p.x < 5 * p.r / 2
  intro hu
  by_cases hsmall : t ≤ 8 * p.r
  · have hb := small_clearance_error hr ht hroot hsmall
    have htri := dist_triangle v u p.x
    rw [dist_comm v u] at htri
    linarith
  · have htroot : 8 ≤ t ^ (1 / 4 : ℝ) := by
      have hrt : p.r ≤ t := by linarith
      have hmono := Real.rpow_le_rpow hr hrt (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    have hb := two_three_quarters_le_quarter ht htroot
    have htri := dist_triangle v u w
    have htri' := dist_triangle u p.x w
    rw [dist_comm v u] at htri
    rw [dist_comm p.x w] at htri'
    linarith

theorem coupled_escape_local_exclusion {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (U V : Path d) {E : Set (Space d)} {w : Space d}
    (hwE : w ∈ E) (hw : w ∈ p.countingLocalBall)
    (hesc : V ∈ p.escapeEvent E) (σ : ℕ) (hσ : (σ : ℝ) ≤ p.r ^ 2)
    (hclose : ∀ s : ℕ, 40 * p.r ^ 2 ≤ (s : ℝ) → ((σ + s : ℕ) : ℝ) ≤ 2 * p.R ^ 2 →
      dist (U (σ + s)) (V s) ≤ p.L + (2 * (σ : ℝ) + s) ^ (3 * p.xi)) :
    ∀ k : ℕ, 41 * p.r ^ 2 ≤ (k : ℝ) → (k : ℝ) ≤ 2 * p.R ^ 2 →
      U k ∉ p.countingLocalBall := by
  intro k hk hkH
  have hσk : σ ≤ k := by exact_mod_cast (show (σ : ℝ) ≤ k by nlinarith [sq_nonneg p.r])
  let s := k - σ
  have heq : σ + s = k := Nat.add_sub_of_le hσk
  have hs : (s : ℝ) = (k : ℝ) - σ := Nat.cast_sub hσk
  have hslo : 40 * p.r ^ 2 ≤ (s : ℝ) := by rw [hs]; linarith
  have hshi : (s : ℝ) ≤ 2 * p.R ^ 2 := by rw [hs]; exact sub_le_self _ (by positivity) |>.trans hkH
  have hs0 : (0 : ℝ) ≤ s := by positivity
  let t : ℝ := (s : ℝ) ^ (4 * p.xi)
  have ht : 0 ≤ t := Real.rpow_nonneg hs0 _
  have hclear : t < dist (V s) w := by
    have h := (hesc.2.1 s (by nlinarith [sq_nonneg p.r]) (by linarith [sq_nonneg p.R])).trans_le
      (infEDist_le_edist_of_mem hwE)
    rw [edist_dist] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp h
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hξ0 : 0 ≤ 3 * p.xi := by unfold xi; positivity
  have hξ1 : 3 * p.xi ≤ 1 := by
    unfold xi
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 100 * (d : ℝ))).mpr
    linarith
  have hbase : 2 * (σ : ℝ) + s ≤ 2 * (s : ℝ) := by nlinarith [sq_nonneg p.r]
  have he := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * (σ : ℝ) + s) hbase hξ0
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs0] at he
  have htwo : (2 : ℝ) ^ (3 * p.xi) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hξ1
  have hid : (s : ℝ) ^ (3 * p.xi) = t ^ (3 / 4 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul hs0]
    congr 1
    ring
  have herr := hclose s hslo (by rwa [heq])
  have hprod := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hs0 (3 * p.xi))
  rw [hid] at he hprod
  rw [← heq]
  exact p.coupled_point_not_countingLocalBall hp ht hw (hesc.2.2.1 s hslo hshi) hclear (by linarith)

end Capacity.Parameters
