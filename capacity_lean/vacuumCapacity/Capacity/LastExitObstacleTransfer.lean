import Capacity.BufferedExitControl
import Capacity.TerminalClearance

/-! Both obstacle conditions transfer from a buffered last exit through the
available concatenation horizon. The terminal remainder is handled separately
by TerminalClearance; spatial route conditions are not asserted here. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Parameters

theorem local_split_covers_escape_avoidance {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {t s : ℕ} (ht : t ≤ p.localExitTime)
    (hs : (s : ℝ) ≤ 2 * p.R ^ 2) : t + s ≤ ⌊3 * p.R ^ 2⌋₊ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from by have := hp.1; omega)
  have hR : 0 ≤ p.R := by unfold R; positivity
  have hr : 0 ≤ p.r := zero_le_one.trans (p.admissible_scale_bounds hp).1
  have hrR := hp.2.2.2.1.trans (div_le_self hR hd1)
  have htN := ht.trans (p.localExitTime_bounds hp).2.2.2.1
  have htR : (t : ℝ) ≤ p.r ^ 2 / 2 :=
    (by exact_mod_cast htN : (t : ℝ) ≤ (⌊p.r ^ 2 / 2⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  apply Nat.le_floor
  push_cast
  nlinarith [pow_le_pow_left₀ hr hrR 2]

theorem buffered_late_suffix_clearance {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (ha : 0 ≤ p.a) (v w : Path d) (A : Set (Space d))
    {t s : ℕ} (hs : p.r ^ 2 / 2 ≤ (s : ℝ)) (hclock : t + s ≤ ⌊3 * p.R ^ 2⌋₊)
    (hbuffer : v ∉ p.bufferedClearanceFailure A)
    (herror : dist (v (t + s)) (w s) ≤ ((t : ℝ) + (t + s : ℕ)) ^ (3 * p.xi)) :
    ENNReal.ofReal ((s : ℝ) ^ (4 * p.xi)) < infEDist (w s) (p.obstacle A) := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hr16 : 16 ≤ p.r := by
    have := Real.add_one_le_exp ((d : ℝ) ^ 2)
    nlinarith [hp.2.2.1]
  have hn8 : 8 ≤ t + s := by
    have hs8 : (8 : ℝ) ≤ s := by nlinarith
    have : 8 ≤ s := by exact_mod_cast hs8
    omega
  have hnlate : ⌊p.r ^ 2 / 2⌋₊ ≤ t + s := by
    apply Nat.floor_le_of_le
    push_cast
    linarith [show (0 : ℝ) ≤ t by positivity]
  have hnT : ((t + s : ℕ) : ℝ) < p.T := by
    have hh : ((t + s : ℕ) : ℝ) ≤ 3 * p.R ^ 2 :=
      (by exact_mod_cast hclock : ((t + s : ℕ) : ℝ) ≤ (⌊3 * p.R ^ 2⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    exact hh.trans_lt (p.three_R_sq_lt_T hp)
  have hclear : ENNReal.ofReal (p.L + 2 * ((t + s : ℕ) : ℝ) ^ (4 * p.xi)) <
      infEDist (v (t + s)) A := by
    apply lt_of_not_ge
    intro hnear
    exact hbuffer ⟨t + s, hnlate, hnT, hnear⟩
  exact p.buffered_suffix_clearance_transfer hp hn8 (by linarith : p.L - p.a ≤ p.L)
    hclear (by simpa only [Nat.cast_add] using herror)

theorem buffered_exit_obstacle_transfer {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    (v w : Path d) (A : Set (Space d)) {c : ℝ} {t : ℕ}
    (hc : p.L - p.a / 2 ≤ c)
    (hexit : lastExitWithin v (cthickening c A) ⌊3 * p.R ^ 2⌋₊ ≤ t)
    (ht : t ≤ p.localExitTime) (hbuffer : v ∉ p.bufferedClearanceFailure A)
    (hclose : ∀ s : ℕ, 1 ≤ s → t + s ≤ ⌊3 * p.R ^ 2⌋₊ →
      dist (v (t + s)) (w s) ≤ ((t : ℝ) + (t + s : ℕ)) ^ (3 * p.xi)) :
    (∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ 2 * p.R ^ 2 → w s ∉ p.obstacle A) ∧
    (∀ s : ℕ, p.r ^ 2 / 2 ≤ (s : ℝ) → (s : ℝ) ≤ 3 * p.R ^ 2 →
      t + s ≤ ⌊3 * p.R ^ 2⌋₊ →
      ENNReal.ofReal ((s : ℝ) ^ (4 * p.xi)) < infEDist (w s) (p.obstacle A)) := by
  have ha0 : 0 ≤ p.a := by rw [ha]; exact (p.chosen_buffer_bounds hp).1.le
  have hlate (s : ℕ) (hs : p.r ^ 2 / 2 ≤ (s : ℝ)) (hclock : t + s ≤ ⌊3 * p.R ^ 2⌋₊) :
      ENNReal.ofReal ((s : ℝ) ^ (4 * p.xi)) < infEDist (w s) (p.obstacle A) := by
    have hs1 : 1 ≤ s := by
      have hr2 : 2 ≤ p.r := by
        have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
        have := Real.add_one_le_exp ((d : ℝ) ^ 2)
        nlinarith [hp.2.2.1]
      have h : (1 : ℝ) ≤ s := by nlinarith
      exact_mod_cast h
    exact p.buffered_late_suffix_clearance hp ha0 v w A hs hclock hbuffer (hclose s hs1 hclock)
  refine ⟨?_, fun s hs _ hclock => hlate s hs hclock⟩
  intro s hs hS hmem
  have hclock := p.local_split_covers_escape_avoidance hp ht hS
  by_cases hearly : (s : ℝ) ≤ p.r ^ 2 / 2
  · have hclear := p.buffered_lastExit_early_transfer hp hd ha v A hc
      (hexit.trans (Nat.le_add_right _ _)) hclock
      (p.early_suffix_coupling_clock hp ht hearly) (hclose s hs hclock)
    rw [infEDist_zero_of_mem hmem] at hclear
    exact not_lt_zero hclear
  · have hclear := hlate s (le_of_not_ge hearly) hclock
    rw [infEDist_zero_of_mem hmem] at hclear
    exact not_lt_zero hclear

end Capacity.Parameters
