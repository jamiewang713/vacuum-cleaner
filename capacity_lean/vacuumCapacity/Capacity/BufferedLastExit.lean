import Capacity.BufferedAvoidance

/-! Finite last-exit upper bounds and transfer of the newly proved buffered clearance.
No transience or all-time last-exit assumption is made. EarlyLastExit derives lower-time
and annular-placement bounds from the Poisson exploration, retaining the H2-related errors.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

/-- Clearance beyond L + 2s survives an error at most s, leaving clearance s from N_b(A).
Extended distances include the empty-obstacle case without a nonemptiness assumption. -/
theorem buffered_clearance_transfer {d : ℕ} {x y : Space d} {A : Set (Space d)}
    {L b s : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s) (hb : b ≤ L)
    (hclear : ENNReal.ofReal (L + 2 * s) < infEDist x A) (herror : dist x y ≤ s) :
    ENNReal.ofReal s < infEDist y (cthickening b A) := by
  by_contra h
  have hnear := le_of_not_gt h
  have herr : edist x y ≤ ENNReal.ofReal s := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal herror
  have hupper : infEDist x A ≤ ENNReal.ofReal (L + 2 * s) := by
    calc
      _ ≤ infEDist y A + edist x y := infEDist_le_infEDist_add_edist
      _ ≤ (infEDist y (cthickening b A) + ENNReal.ofReal b) + edist x y :=
        add_le_add infEDist_le_infEDist_cthickening_add le_rfl
      _ ≤ (ENNReal.ofReal s + ENNReal.ofReal L) + ENNReal.ofReal s :=
        add_le_add (add_le_add hnear (ENNReal.ofReal_le_ofReal hb)) herr
      _ = _ := by
        rw [← ENNReal.ofReal_add hs hL, ← ENNReal.ofReal_add (add_nonneg hs hL) hs]
        congr 1
        ring
  exact (not_lt_of_ge hupper) hclear

namespace Parameters

theorem early_time_cutoff_pos {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    0 < ⌊p.r ^ 2 / 2⌋₊ := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hr2 : 2 ≤ p.r := by
    have h := Real.add_one_le_exp ((d : ℝ) ^ 2)
    nlinarith [hp.2.2.1]
  apply Nat.floor_pos.mpr
  nlinarith

theorem lastExitWithin_bad_event_subset_buffered_failure {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (A E : Set (Space d))
    (hE : E ⊆ cthickening p.L A) {H : ℕ} (hH : (H : ℝ) < p.T) :
    {v : Path d | ⌊p.r ^ 2 / 2⌋₊ < lastExitWithin v E H} ⊆ p.bufferedClearanceFailure A := by
  intro v hv
  by_contra hbad
  have hlast : lastExitWithin v E H ≤ ⌊p.r ^ 2 / 2⌋₊ :=
    lastExitWithin_le_of_no_late_visits v E H _ (p.early_time_cutoff_pos hp) (by
      intro n hncut hnH hnE
      apply hbad
      refine ⟨n, hncut, lt_of_le_of_lt (by exact_mod_cast hnH) hH, ?_⟩
      exact cthickening_mono (le_add_of_nonneg_right (by positivity)) A
        (hE hnE))
  exact (not_lt_of_ge hlast) hv

theorem nonheavy_finite_lastExit_upper_tail {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] {A : Set (Space d)}
    (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    (E : Set (Space d)) (hE : E ⊆ cthickening p.L A)
    {H : ℕ} (hH : (H : ℝ) < p.T) :
    law u {v | ⌊p.r ^ 2 / 2⌋₊ < lastExitWithin v E H} ≤
      ENNReal.ofReal C * ENNReal.ofReal
        (bufferedAvoidanceConstant d * p.r ^ bufferedAvoidanceExponent d) :=
  (measure_mono (p.lastExitWithin_bad_event_subset_buffered_failure hp A E hE hH)).trans
    (p.buffered_nonheavy_avoidance_bound hp hH1 u hA hn)

/-- The original obstacle is covered whenever its buffer a is nonnegative. This does not
choose the still-unspecified buffer or impose a new condition on AdmissibleScales. -/
theorem nonheavy_obstacle_lastExit_upper_tail {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (ha : 0 ≤ p.a) {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] {A : Set (Space d)}
    (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {H : ℕ} (hH : (H : ℝ) < p.T) :
    law u {v | ⌊p.r ^ 2 / 2⌋₊ < lastExitWithin v (p.obstacle A) H} ≤
      ENNReal.ofReal C * ENNReal.ofReal
        (bufferedAvoidanceConstant d * p.r ^ bufferedAvoidanceExponent d) :=
  p.nonheavy_finite_lastExit_upper_tail hp hH1 u hA hn (p.obstacle A)
    (cthickening_mono (by linarith : p.L - p.a ≤ p.L) A) hH

theorem concatenation_error_le_clearance {d : ℕ} (p : Parameters d)
    (t n : ℕ) (ht : t ≤ n) (hn : 8 ≤ n) :
    ((t + n : ℕ) : ℝ) ^ (3 * p.xi) ≤ (n : ℝ) ^ (4 * p.xi) := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : ((t + n : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (show t + n ≤ 2 * n by omega)
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((t + n : ℕ) : ℝ)) hsum 3
  have hcubic : (((t + n : ℕ) : ℝ) ^ 3) ≤ (n : ℝ) ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hn8 (show 0 ≤ (n : ℝ) ^ 3 by positivity)
    nlinarith
  have hξ : 0 ≤ p.xi := by unfold xi; positivity
  have h := Real.rpow_le_rpow (by positivity) hcubic hξ
  simpa only [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((t + n : ℕ) : ℝ)),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n), Nat.cast_ofNat] using h

/-- The required suffix clearance follows from the stronger absolute-time clearance and
the actual concatenation error envelope. This is only a deterministic transfer, not a
construction of the coupling or an assertion of exact prefix agreement. -/
theorem buffered_suffix_clearance_transfer {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {t s : ℕ} (hn : 8 ≤ t + s)
    {x y : Space d} {A : Set (Space d)} {b : ℝ} (hb : b ≤ p.L)
    (hclear : ENNReal.ofReal (p.L + 2 * ((t + s : ℕ) : ℝ) ^ (4 * p.xi)) < infEDist x A)
    (herror : dist x y ≤ ((t + (t + s) : ℕ) : ℝ) ^ (3 * p.xi)) :
    ENNReal.ofReal ((s : ℝ) ^ (4 * p.xi)) < infEDist y (cthickening b A) := by
  have hL : 0 ≤ p.L := le_trans (by norm_num) (p.admissible_scale_bounds hp).2.1
  have herror' : dist x y ≤ ((t + s : ℕ) : ℝ) ^ (4 * p.xi) :=
    herror.trans (p.concatenation_error_le_clearance t (t + s) (by omega) hn)
  have htransfer := buffered_clearance_transfer hL (by positivity) hb hclear herror'
  have hpow : (s : ℝ) ^ (4 * p.xi) ≤ ((t + s : ℕ) : ℝ) ^ (4 * p.xi) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show s ≤ t + s by omega))
      (by unfold xi; positivity)
  exact (ENNReal.ofReal_le_ofReal hpow).trans_lt htransfer

end Parameters
end Capacity
