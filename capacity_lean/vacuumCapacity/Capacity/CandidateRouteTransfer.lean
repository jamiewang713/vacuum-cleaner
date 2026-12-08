import Capacity.CommonCleanerRoute
import Capacity.LastExitObstacleTransfer

/-! The common actual route supplies both spatial conditions of the original
escape event for every candidate suffix. The clocks stay within the given
comparison horizons; obstacle conditions use the existing buffered-exit proof. -/

noncomputable section
open MeasureTheory Set Metric
namespace Capacity

theorem route_exclusion_radius_ge {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    r ≤ if n ≤ ⌊r ^ (5 / 2 : ℝ)⌋₊ then r else (n : ℝ) ^ (2 / 5 : ℝ) := by
  split_ifs with hn
  · exact le_rfl
  · have hnmin : r ^ (5 / 2 : ℝ) ≤ (n : ℝ) := by
      have hf := Nat.lt_floor_add_one (r ^ (5 / 2 : ℝ))
      have hi : (⌊r ^ (5 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ n := by
        exact_mod_cast (show ⌊r ^ (5 / 2 : ℝ)⌋₊ + 1 ≤ n by omega)
      linarith
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ r ^ (5 / 2 : ℝ))
      hnmin (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [← Real.rpow_mul (by linarith : 0 ≤ r)] at h
    norm_num at h
    exact h

theorem Parameters.common_route_candidate_spatial {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) (v w : Path d) {t : ℕ}
    (ht : t ≤ p.localExitTime)
    (hroute : v ∈ commonCleanerRoute p.x p.r p.R p.localExitTime ⌊2 * p.R ^ 2⌋₊)
    (hclose : ∀ n : ℕ, 1 ≤ n → t + n ≤ ⌊3 * p.R ^ 2⌋₊ →
      dist (v (t + n)) (w n) ≤ ((t : ℝ) + (t + n : ℕ)) ^ (3 * p.xi)) :
    (∀ n : ℕ, 40 * p.r ^ 2 ≤ (n : ℝ) → (n : ℝ) ≤ 2 * p.R ^ 2 →
      w n ∉ p.enlargedBall) ∧
    (∀ n : ℕ, p.R ^ 2 ≤ (n : ℝ) → (n : ℝ) ≤ 2 * p.R ^ 2 →
      w n ∈ p.innerBall) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrR : p.r * (d : ℝ) ≤ p.R := (le_div_iff₀ hd0).mp hp.2.2.2.1
  obtain ⟨hr, hrR', hR⟩ := route_strong_scale_outer_radius (by omega : 64 ≤ d) hscale hrR
  have hN : (p.localExitTime : ℝ) ≤ p.r ^ 2 / 2 :=
    (by exact_mod_cast (p.localExitTime_bounds hp).2.2.2.1 :
      (p.localExitTime : ℝ) ≤ (⌊p.r ^ 2 / 2⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have htR : (t : ℝ) ≤ p.localExitTime := by exact_mod_cast ht
  have hNr : (p.localExitTime : ℝ) ≤ p.R ^ 2 / 2 := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ p.r) hrR' 2]
  have hbmax : ((t + p.localExitTime : ℕ) : ℝ) ≤ 2 * p.r ^ 2 := by
    push_cast
    nlinarith [sq_nonneg p.r]
  obtain ⟨_, _, hα0, hα⟩ := p.local_exclusion_error_exponents (by omega)
  refine ⟨?_, ?_⟩
  · intro n hn hnH
    obtain ⟨hkn, hsmin, hsn, _, hclock, _, _⟩ := candidate_suffix_route_clock ht hN hn
    let s := t + n - p.localExitTime
    have heq : p.localExitTime + s = t + n := Nat.add_sub_of_le hkn
    have hsH : s ≤ ⌊2 * p.R ^ 2⌋₊ := hsn.trans (Nat.le_floor hnH)
    have hfar := hroute.1 s hsmin hsH
    rw [heq] at hfar
    have herr := p.route_concat_exclusion_margin (by omega) hr
      (show (0 : ℝ) ≤ (t + p.localExitTime : ℕ) by positivity) hbmax s
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := by nlinarith [sq_nonneg (p.r - 1)]
      exact_mod_cast this
    have hc := hclose n hn1 (p.local_split_covers_escape_avoidance hp ht hnH)
    have hcclock : (t : ℝ) + ((t + n : ℕ) : ℝ) = ((t + p.localExitTime : ℕ) : ℝ) + s := by
      exact_mod_cast hclock
    rw [hcclock] at hc
    have ht' := dist_triangle (v (t + n)) (w n) p.x
    have hradius := route_exclusion_radius_ge hr s
    change ¬ dist (w n) p.x < 3 * p.r
    intro hnear
    linarith
  · intro n hn hnH
    obtain ⟨hkn, hsmin, hsn⟩ := candidate_inner_route_clock ht hNr hn
    let s := t + n - p.localExitTime
    have heq : p.localExitTime + s = t + n := Nat.add_sub_of_le hkn
    have hsH : s ≤ ⌊2 * p.R ^ 2⌋₊ := hsn.trans (Nat.le_floor hnH)
    have hin := hroute.2 s hsmin hsH
    rw [heq] at hin
    have hsmax : (s : ℝ) ≤ 2 * p.R ^ 2 := (by exact_mod_cast hsn : (s : ℝ) ≤ n).trans hnH
    have herr := route_inner_discrepancy_bound hr hrR' hR
      (show (0 : ℝ) ≤ (t + p.localExitTime : ℕ) by positivity) hbmax
      (show (0 : ℝ) ≤ s by positivity) hsmax hα0 hα
    have hn1 : 1 ≤ n := by
      have hR2 : (2 : ℝ) ≤ p.R := by nlinarith [hR]
      have : (1 : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have hc := hclose n hn1 (p.local_split_covers_escape_avoidance hp ht hnH)
    have hclock : t + (t + n) = (t + p.localExitTime) + s := by dsimp [s]; omega
    have hcclock : (t : ℝ) + ((t + n : ℕ) : ℝ) = ((t + p.localExitTime : ℕ) : ℝ) + s := by
      exact_mod_cast hclock
    rw [hcclock] at hc
    have ht' := dist_triangle (w n) (v (t + n)) 0
    rw [dist_comm (w n) (v (t + n))] at ht'
    simp only [dist_zero_right] at ht'
    have hfrac : 4 / (d : ℝ) ≤ 1 / 16 := by
      apply (div_le_iff₀ hd0).mpr
      have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hmargin := mul_le_mul_of_nonneg_right hfrac (by linarith : 0 ≤ p.R)
    change dist (w n) 0 < (1 - 4 / (d : ℝ)) * p.R
    rw [dist_zero_right]
    nlinarith

theorem Parameters.buffered_common_route_truncated_escape {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) (v w : Path d) (A : Set (Space d))
    {c : ℝ} {t : ℕ} (hc : p.L - p.a / 2 ≤ c)
    (hexit : lastExitWithin v (cthickening c A) ⌊3 * p.R ^ 2⌋₊ ≤ t)
    (ht : t ≤ p.localExitTime) (hbuffer : v ∉ p.bufferedClearanceFailure A)
    (hroute : v ∈ commonCleanerRoute p.x p.r p.R p.localExitTime ⌊2 * p.R ^ 2⌋₊)
    (hclose : ∀ s : ℕ, 1 ≤ s → t + s ≤ ⌊3 * p.R ^ 2⌋₊ →
      dist (v (t + s)) (w s) ≤ ((t : ℝ) + (t + s : ℕ)) ^ (3 * p.xi)) :
    w ∈ p.truncatedEscapeEvent (p.obstacle A) t := by
  obtain ⟨havoid, hclear⟩ := p.buffered_exit_obstacle_transfer hp hd ha v w A hc hexit ht hbuffer hclose
  exact ⟨havoid, hclear, p.common_route_candidate_spatial hp hd hscale v w ht hroute hclose⟩

end Capacity
