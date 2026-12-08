import Capacity.FreshCellAccess
import Capacity.FirstVisitShell

/-! A deterministic repair for the grazing-cell problem in Lemma 7.
The capacity definition is unchanged. Slightly expanded auxiliary balls make
every usable cell meet either a visited position or the swept-volume threshold.
No conditional access estimate for these larger balls is asserted here. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Parameters

def discoveryRadius {d : ℕ} (p : Parameters d) : ℝ :=
  p.L + p.L / (200 * (d : ℝ)) + 3 * Real.sqrt d

theorem discoveryRadius_bounds {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) :
    p.L ≤ p.discoveryRadius ∧ p.discoveryRadius ≤ p.L + p.L / (100 * (d : ℝ)) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L hp)
  have hsqrt : Real.sqrt (d : ℝ) ≤ d := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
  have he := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (d : ℝ) / 2) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hd2 : (600 * 384 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hd2 (sq_nonneg (d : ℝ))
  have hexp : 600 * (d : ℝ) ^ 2 ≤ Real.exp ((d : ℝ) / 2) := by
    nlinarith [pow_nonneg hd0.le 3]
  have hroot : 600 * (d : ℝ) * Real.sqrt d ≤ p.L := by
    have h := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 600 * (d : ℝ))
    nlinarith [hexp.trans (p.exp_half_dim_le_L hp)]
  have hsmall : 3 * Real.sqrt d ≤ p.L / (200 * (d : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 200 * (d : ℝ))).mpr
    nlinarith
  unfold discoveryRadius
  have hfrac : 0 ≤ p.L / (200 * (d : ℝ)) := by positivity
  constructor
  · linarith [Real.sqrt_nonneg (d : ℝ)]
  · have heq : p.L / (100 * (d : ℝ)) = 2 * (p.L / (200 * (d : ℝ))) := by ring
    linarith

theorem discoveryRadius_time_local {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) :
    (annularEntranceTime d p.discoveryRadius : ℝ) ≤ p.r ^ 2 / 16 := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr64 : 64 ≤ p.r := by nlinarith [Real.add_one_le_exp ((d : ℝ) ^ 2), hp.2.2.1]
  have hL : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L hp)
  have hLs : p.L ≤ Real.sqrt p.r := by
    rw [L, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    apply (div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mpr
    linarith
  have hsq := Real.sq_sqrt (show 0 ≤ p.r by linarith)
  have hs8 : 8 ≤ Real.sqrt p.r := by nlinarith [Real.sqrt_nonneg p.r]
  have h8L : 8 * p.L ≤ p.r := by nlinarith
  have hb := p.discoveryRadius_bounds hp hd
  have hf : p.L / (100 * (d : ℝ)) ≤ p.L := div_le_self hL.le (by nlinarith)
  have hρ : p.discoveryRadius ≤ 2 * p.L := by linarith [hb.2]
  have htime := (annularEntranceTime_bounds (by omega)
    ((p.exp_half_dim_le_L hp).trans hb.1)).2.2
  have hpow := pow_le_pow_left₀ (hL.le.trans hb.1) hρ 2
  have hpowr := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * p.L) h8L 2
  nlinarith

theorem expanded_discovery_local {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) {k : GridIndex d} {w : Space d}
    (hlocal : (p.cell k ∩ ball p.x (2 * p.r)).Nonempty)
    (hw : w ∈ ball (p.gridCenter k) p.discoveryRadius) : w ∈ p.countingLocalBall := by
  obtain ⟨z, hz, hx⟩ := hlocal
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L hp)
  have hsmall : p.L / (100 * (d : ℝ)) + p.L / (200 * (d : ℝ)) ≤ p.L := by
    have h1 := div_le_div_of_nonneg_left hL.le (by norm_num : (0 : ℝ) < 4)
      (show (4 : ℝ) ≤ 100 * (d : ℝ) by linarith)
    have h2 := div_le_div_of_nonneg_left hL.le (by norm_num : (0 : ℝ) < 4)
      (show (4 : ℝ) ≤ 200 * (d : ℝ) by linarith)
    linarith
  have hρ := (p.discoveryRadius_bounds hp hd).2
  have hzdist := p.cell_dist_gridCenter_sharp hp hz
  have ht := dist_triangle w (p.gridCenter k) z
  rw [dist_comm (p.gridCenter k) z] at ht
  have htx := dist_triangle w z p.x
  have hwd : dist w (p.gridCenter k) < p.discoveryRadius := hw
  have hzx : dist z p.x < 2 * p.r := hx
  change dist w p.x < 5 * p.r / 2
  linarith [p.four_mul_L_le_r hp]

theorem usable_cell_expanded_visit_or_volume {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (v : Path d) (n : ℕ) {k : GridIndex d}
    (hk : p.annularUsable (pathHistory v n) k) :
    (∃ j ≤ n, v j ∈ ball (p.gridCenter k) p.discoveryRadius) ∨
      (1 / 4 : ℝ≥0∞) < volume (ball (p.gridCenter k) p.discoveryRadius ∩ pathHistory v n) := by
  have hd : 0 < d := by have := hp.1; omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
  have hL : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L hp)
  obtain ⟨z, hz, _, hzdist⟩ := hk.1
  have hrad : p.L < p.L + Real.sqrt d := by linarith
  obtain ⟨b, hb, hzb⟩ := infEDist_lt_iff.mp
    (hzdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hrad))
  have hzb' : dist z b < p.L + Real.sqrt d := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hzb
  have hzcenter := p.cell_dist_gridCenter_sharp hp hz
  have hbdeep : b ∈ ball (p.gridCenter k) (p.discoveryRadius - 2 * Real.sqrt d) := by
    change dist b (p.gridCenter k) < _
    have htri := dist_triangle b z (p.gridCenter k)
    rw [dist_comm b z] at htri
    unfold discoveryRadius
    linarith
  by_cases hvisit : ∃ j ≤ n, v j ∈ ball (p.gridCenter k) p.discoveryRadius
  · exact Or.inl hvisit
  apply Or.inr
  by_contra hvol
  have hv : volume (ball (p.gridCenter k) p.discoveryRadius ∩ pathHistory v n) ≤ 1 / 4 :=
    le_of_not_gt hvol
  cases n with
  | zero =>
    have hb0 : b = v 0 := hb
    apply hvisit
    refine ⟨0, le_rfl, ?_⟩
    rw [← hb0]
    exact ball_subset_ball (by linarith) hbdeep
  | succ n =>
    have hfirst : ∀ j < n + 1, v j ∉ ball (p.gridCenter k) p.discoveryRadius := by
      intro j hj hvj
      exact hvisit ⟨j, hj.le, hvj⟩
    have hshell := first_visit_closed_history_shell v (p.gridCenter k) (by omega)
      hsqrt (show 2 * Real.sqrt d ≤ p.discoveryRadius by
        have hfrac : 0 ≤ p.L / (200 * (d : ℝ)) := by positivity
        unfold discoveryRadius; linarith)
      (first_visit_shell_radius_volume hd) hfirst hv
    exact hshell (subset_closure hb) hbdeep

end Capacity.Parameters
