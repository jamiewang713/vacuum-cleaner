import Capacity.AnnularEntranceTime
import Capacity.BufferedLastExit

/-! Uniform deterministic old-history avoidance for the corrected entrance
time. The general buffer condition is specialized to the manuscript's choice
a = L/(5d) in BufferChoice.lean.
No coupling probability or conditional access estimate is assumed or proved. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Parameters

theorem entrance_error_scale {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    p.L ^ (3 / 25 : ℝ) ≤ (10 / 13 : ℝ) * p.L / d := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hdpos : (0 : ℝ) < d := by linarith
  have hLpos : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L hp)
  have he := Real.sum_le_exp_of_nonneg
    (by positivity : (0 : ℝ) ≤ 11 * (d : ℝ) / 25) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hexp : (13 / 10 : ℝ) * d ≤ Real.exp (11 * (d : ℝ) / 25) := by
    nlinarith [sq_nonneg ((d : ℝ) - 4),
      mul_nonneg (sq_nonneg ((d : ℝ) - 4)) (sub_nonneg.mpr hd4)]
  have hpower := Real.rpow_le_rpow (Real.exp_pos _).le (p.exp_half_dim_le_L hp)
    (by norm_num : (0 : ℝ) ≤ 22 / 25)
  rw [← Real.exp_mul, show ((d : ℝ) / 2) * (22 / 25 : ℝ) = 11 * d / 25 by ring] at hpower
  have hlower := hexp.trans hpower
  have hmul := mul_le_mul_of_nonneg_right hlower
    (Real.rpow_nonneg hLpos.le (3 / 25 : ℝ))
  rw [← Real.rpow_add hLpos, show (22 / 25 : ℝ) + 3 / 25 = 1 by norm_num,
    Real.rpow_one] at hmul
  apply (le_div_iff₀ hdpos).mpr
  nlinarith

theorem early_concatenation_error_le {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    {σ s : ℕ} (hσ : (σ : ℝ) ≤ p.r ^ 2 / 16) (hs : (s : ℝ) ≤ p.r ^ 2 / 2) :
    (2 * (σ : ℝ) + s) ^ (3 * p.xi) ≤ (10 / 13 : ℝ) * p.L / d := by
  have hrpos : 0 < p.r := (Real.exp_pos _).trans_le hp.2.2.1
  have hξ : 0 ≤ 3 * p.xi := by unfold xi; positivity
  have hbase : 2 * (σ : ℝ) + s ≤ p.r ^ 2 := by nlinarith [sq_nonneg p.r]
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * (σ : ℝ) + s) hbase hξ
  have heq : (p.r ^ 2) ^ (3 * p.xi) = p.L ^ (3 / 25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le, L, ← Real.rpow_mul hrpos.le]
    congr 1
    unfold xi
    ring
  rw [heq] at hpow
  exact hpow.trans (p.entrance_error_scale hp)

/-- A sufficient buffer interval, containing the chosen buffer L/(5d).
The strictly positive margin is uniform over the original parameter range. -/
theorem early_history_buffer_margin {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    (ha : p.a ≤ p.L / (5 * (d : ℝ))) {σ s : ℕ}
    (hσ : (σ : ℝ) ≤ p.r ^ 2 / 16) (hs : (s : ℝ) ≤ p.r ^ 2 / 2) :
    p.a + (2 * (σ : ℝ) + s) ^ (3 * p.xi) +
      (67 / 2600 : ℝ) * p.L / d ≤ 199 * p.L / (200 * (d : ℝ)) := by
  have he := p.early_concatenation_error_le hp hσ hs
  have hid : p.L / (5 * (d : ℝ)) + (10 / 13 : ℝ) * p.L / d +
      (67 / 2600 : ℝ) * p.L / d = 199 * p.L / (200 * (d : ℝ)) := by ring
  linarith

theorem coupled_escape_history_avoidance {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (ha : p.a ≤ p.L / (5 * (d : ℝ)))
    (U V : Path d) {A : Set (Space d)} (hesc : V ∈ p.escapeEvent (p.obstacle A))
    (σ : ℕ) (hσ : (σ : ℝ) ≤ p.r ^ 2 / 16)
    (hclose : ∀ s : ℕ, 1 ≤ s → ((σ + s : ℕ) : ℝ) ≤ 2 * p.R ^ 2 →
      dist (U (σ + s)) (V s) ≤ p.L - 199 * p.L / (200 * (d : ℝ)) +
        (2 * (σ : ℝ) + s) ^ (3 * p.xi)) :
    ∀ s : ℕ, 1 ≤ s → ((σ + s : ℕ) : ℝ) ≤ 2 * p.R ^ 2 → U (σ + s) ∉ A := by
  intro s hs hsH hmem
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hdpos : (0 : ℝ) < d := by linarith
  have hLpos : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L hp)
  have haL : p.a ≤ p.L := ha.trans (div_le_self hLpos.le (by nlinarith))
  have hc : 0 ≤ p.L - p.a := sub_nonneg.mpr haL
  have hsource : (s : ℝ) ≤ 2 * p.R ^ 2 := by
    push_cast at hsH
    linarith [Nat.cast_nonneg (α := ℝ) σ]
  have hdist := hclose s hs hsH
  by_cases hearly : (s : ℝ) ≤ p.r ^ 2 / 2
  · have hmargin := p.early_history_buffer_margin hp ha hσ hearly
    have hdist' : dist (V s) (U (σ + s)) ≤ p.L - p.a := by
      rw [dist_comm]
      have hpos : 0 < (67 / 2600 : ℝ) * p.L / d := by positivity
      linarith
    exact hesc.1 s hs hsource (mem_cthickening_of_dist_le (V s) (U (σ + s))
      (p.L - p.a) A hmem hdist')
  · have hr16 : 16 ≤ p.r := by
      have he := Real.add_one_le_exp ((d : ℝ) ^ 2)
      nlinarith [hp.2.2.1]
    have hs8 : 8 ≤ s := by exact_mod_cast (show (8 : ℝ) ≤ s by nlinarith)
    have ht : 2 * σ ≤ s := by exact_mod_cast
      (show 2 * (σ : ℝ) ≤ s by nlinarith [sq_nonneg p.r])
    have herr : (2 * (σ : ℝ) + s) ^ (3 * p.xi) ≤ (s : ℝ) ^ (4 * p.xi) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        p.concatenation_error_le_clearance (2 * σ) s ht hs8
    have ha' : p.a ≤ 199 * p.L / (200 * (d : ℝ)) := by
      have hpos : 0 ≤ p.L / d := by positivity
      have heq : p.L / (5 * (d : ℝ)) = (1 / 5 : ℝ) * (p.L / d) := by ring
      have heq' : 199 * p.L / (200 * (d : ℝ)) = (199 / 200 : ℝ) * (p.L / d) := by ring
      rw [heq']
      rw [heq] at ha
      nlinarith
    have hb0 : 0 ≤ (s : ℝ) ^ (4 * p.xi) := by positivity
    have hclear := hesc.2.1 s (le_of_not_ge hearly) (by nlinarith [sq_nonneg p.R])
    rw [obstacle, infEDist_cthickening] at hclear
    have hpoint := (tsub_le_tsub_right (infEDist_le_edist_of_mem (x := V s) hmem)
      (ENNReal.ofReal (p.L - p.a)))
    have hlt := hclear.trans_le hpoint
    rw [edist_dist, ← ENNReal.ofReal_sub _ hc] at hlt
    have hreal := ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0 |>.mp hlt
    rw [dist_comm (V s)] at hreal
    linarith

end Capacity.Parameters
