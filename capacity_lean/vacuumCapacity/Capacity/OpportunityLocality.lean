import Capacity.EscapeGeometry

/-! Active-cell discoveries occur in the local region used for opportunity counting.
The required radius and cell bounds follow from the original admissible scales. -/

noncomputable section

open Set Metric
open scoped BigOperators

namespace Capacity

theorem dist_le_sqrt_dim_mul_of_coordinates {d : ℕ} {z c : Space d} {b : ℝ}
    (hb : 0 ≤ b) (hcoord : ∀ i, |z i - c i| ≤ b) : dist z c ≤ Real.sqrt d * b := by
  have hsum : (∑ i : Fin d, dist (z i) (c i) ^ 2) ≤ (d : ℝ) * b ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin d, b ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = _ := by simp
  rw [← PiLp.dist_sq_eq_of_L2] at hsum
  have hsq : (Real.sqrt d * b) ^ 2 = (d : ℝ) * b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)]
  have hnonneg : 0 ≤ Real.sqrt d * b := mul_nonneg (Real.sqrt_nonneg _) hb
  nlinarith [dist_nonneg (x := z) (y := c)]

namespace Parameters

theorem two_mul_L_le_r {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    2 * p.L ≤ p.r := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hd0 : (0 : ℝ) < d := by linarith
  have hr4 : 4 ≤ p.r := by
    have h := Real.add_one_le_exp ((d : ℝ) ^ 2)
    nlinarith [hp.2.2.1]
  have hα : 1 / (2 * (d : ℝ)) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mpr
    linarith
  have hL : p.L ≤ Real.sqrt p.r := by
    rw [L, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hα
  have hsq := Real.sq_sqrt (show 0 ≤ p.r by linarith)
  have hroot : 2 ≤ Real.sqrt p.r := by nlinarith [Real.sqrt_nonneg p.r]
  nlinarith

theorem cell_dist_gridCenter_le_L {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    {k : GridIndex d} {z : Space d} (hz : z ∈ p.cell k) : dist z (p.gridCenter k) ≤ p.L := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from by have := hp.1; omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hL0 : 0 ≤ p.L := (show (0 : ℝ) ≤ 1 by norm_num).trans (p.admissible_scale_bounds hp).2.1
  have hpow : Real.sqrt d ≤ (d : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hδ : 0 ≤ p.delta / 2 := div_nonneg (p.delta_pos_of_admissible hp).le (by norm_num)
  refine (dist_le_sqrt_dim_mul_of_coordinates hδ hz).trans ?_
  rw [show Real.sqrt d * (p.delta / 2) =
    p.L * Real.sqrt d / (200 * (d : ℝ) ^ (3 / 2 : ℝ)) by unfold delta; ring]
  apply (div_le_iff₀ (by positivity : 0 < 200 * (d : ℝ) ^ (3 / 2 : ℝ))).mpr
  nlinarith [mul_le_mul_of_nonneg_left hpow hL0,
    show 0 ≤ p.L * (d : ℝ) ^ (3 / 2 : ℝ) by positivity]

theorem local_cell_discovery_mem_enlargedBall {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {k : GridIndex d} {w : Space d}
    (hlocal : (p.cell k ∩ ball p.x (2 * p.r)).Nonempty)
    (hw : w ∈ ball (p.gridCenter k) p.L) : w ∈ p.enlargedBall := by
  obtain ⟨z, hzcell, hzx⟩ := hlocal
  have hzcenter : dist (p.gridCenter k) z ≤ p.L := by
    simpa only [dist_comm] using p.cell_dist_gridCenter_le_L hp hzcell
  have hwdist : dist w (p.gridCenter k) < p.L := hw
  have hzdist : dist z p.x < 2 * p.r := hzx
  have hscale := p.two_mul_L_le_r hp
  change dist w p.x < 3 * p.r
  linarith [dist_triangle w (p.gridCenter k) p.x, dist_triangle (p.gridCenter k) z p.x]

end Parameters
end Capacity
