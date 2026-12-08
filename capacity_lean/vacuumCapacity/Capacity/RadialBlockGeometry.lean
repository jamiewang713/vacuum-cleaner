import Mathlib.Tactic

/-! Deterministic radial geometry for the elementary Brownian block argument.
The scalar strip and transverse envelope are events, not model assumptions.
This file proves their geometric implication for every allowed radial start. -/

noncomputable section

namespace Capacity

/-- A transverse squared displacement is absorbed by the radial depth margin.
The same bound holds at every starting radius between L/2 and L-delta. -/
theorem radial_square_margin {L δ v b z r : ℝ}
    (_hL : 0 < L) (hδ : 0 < δ) (hv : v ≤ L / 2) (hb : b ≤ v)
    (hr : L / 2 ≤ r) (hrδ : r ≤ L - δ)
    (hz : z < L * (v - b)) :
    (r + δ - v) ^ 2 + z < (L - b) ^ 2 := by
  have hactual : 0 ≤ r + δ - v := by linarith
  have hworst : 0 ≤ L - v := by linarith
  have hle : r + δ - v ≤ L - v := by linarith
  have hsq : (r + δ - v) ^ 2 ≤ (L - v) ^ 2 :=
    (sq_le_sq₀ hactual hworst).mpr hle
  have hprod : 0 ≤ (v - b) * (L - v - b) :=
    mul_nonneg (sub_nonneg.mpr hb) (by linarith)
  nlinarith

/-- The dimension threshold controls the scalar position throughout a block.
All dimensional and time losses are displayed explicitly. -/
theorem radial_depth_le_half {L δ h d κ H σ s Y : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hκ : 0 ≤ κ) (hH : 0 ≤ H)
    (hσ : 0 < σ) (hδh : δ ≤ h) (hdh : d * h ≤ L)
    (hd : 9 + 2 * κ * H ≤ d) (hs : s ≤ H * h ^ 2 / σ ^ 2)
    (hY : Y ≤ 4 * h) :
    δ / 2 + Y + κ * d * σ ^ 2 * s / L ≤ L / 2 := by
  have hd0 : 0 ≤ d := by nlinarith [mul_nonneg hκ hH]
  have htime : σ ^ 2 * s ≤ H * h ^ 2 := by
    have ht := (le_div_iff₀ (sq_pos_of_pos hσ)).mp hs
    nlinarith
  have htime' := mul_le_mul_of_nonneg_left htime (mul_nonneg hκ hd0)
  have hscale := mul_le_mul_of_nonneg_left hdh (mul_nonneg (mul_nonneg hκ hH) hh.le)
  have hdrift : κ * d * σ ^ 2 * s / L ≤ κ * H * h := by
    apply (div_le_iff₀ hL).mpr
    nlinarith [htime', hscale]
  have hdim := mul_le_mul_of_nonneg_right hd hh.le
  nlinarith

/-- The scalar strip and transverse envelope force the protected outer ball,
with a strict delta/4 margin, at every starting radius in the given shell. -/
theorem radial_strip_outer {L δ h d κ M H σ s Y z r : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hh : 0 < h) (hM : 0 ≤ M)
    (hκ : 16 * M ≤ κ) (hH : 0 ≤ H) (hσ : 0 < σ) (hs0 : 0 ≤ s)
    (hδh : δ ≤ h) (hdh : d * h ≤ L) (hd : 9 + 2 * κ * H ≤ d)
    (hs : s ≤ H * h ^ 2 / σ ^ 2) (hY0 : 0 ≤ Y) (hY : Y ≤ 4 * h)
    (hr : L / 2 ≤ r) (hrδ : r ≤ L - δ)
    (hz : z ≤ δ * L / 8 + 16 * M * d * σ ^ 2 * s) :
    (r + δ / 2 - Y - κ * d * σ ^ 2 * s / L) ^ 2 + z < (L - δ / 4) ^ 2 := by
  have hκ0 : 0 ≤ κ := by linarith
  have hd0 : 0 ≤ d := by nlinarith [mul_nonneg hκ0 hH]
  let u := κ * d * σ ^ 2 * s / L
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hmargin : z < L * (δ / 2 + Y + u - δ / 4) := by
    have hslope := mul_le_mul_of_nonneg_right hκ
      (mul_nonneg (mul_nonneg hd0 (sq_nonneg σ)) hs0)
    have hLu : L * u = κ * d * σ ^ 2 * s := by dsimp [u]; field_simp
    have hδL : 0 < δ * L := mul_pos hδ hL
    have hLY : 0 ≤ L * Y := mul_nonneg hL.le hY0
    nlinarith
  have hbound := radial_square_margin hL hδ
    (radial_depth_le_half hL hh hκ0 hH hσ hδh hdh hd hs hY)
    (by dsimp [u] at hu ⊢; linarith : δ / 4 ≤ δ / 2 + Y + u)
    hr hrδ hmargin
  convert hbound using 1; ring

/-- At the terminal time the higher scalar target forces depth 2h. -/
theorem radial_strip_terminal {L δ h d κ M H σ s Y z r : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hh : 0 < h) (hM : 0 ≤ M)
    (hκ : 16 * M ≤ κ) (hH : 0 ≤ H) (hσ : 0 < σ) (hs0 : 0 ≤ s)
    (hδh : δ ≤ h) (hdh : d * h ≤ L) (hd : 9 + 2 * κ * H ≤ d)
    (hs : s ≤ H * h ^ 2 / σ ^ 2) (hY0 : 2 * h ≤ Y) (hY : Y ≤ 4 * h)
    (hr : L / 2 ≤ r) (hrδ : r ≤ L - δ)
    (hz : z ≤ δ * L / 8 + 16 * M * d * σ ^ 2 * s) :
    (r + δ / 2 - Y - κ * d * σ ^ 2 * s / L) ^ 2 + z < (L - 2 * h) ^ 2 := by
  have hκ0 : 0 ≤ κ := by linarith
  have hd0 : 0 ≤ d := by nlinarith [mul_nonneg hκ0 hH]
  let u := κ * d * σ ^ 2 * s / L
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hmargin : z < L * (δ / 2 + Y + u - 2 * h) := by
    have hslope := mul_le_mul_of_nonneg_right hκ
      (mul_nonneg (mul_nonneg hd0 (sq_nonneg σ)) hs0)
    have hLu : L * u = κ * d * σ ^ 2 * s := by dsimp [u]; field_simp
    have hδL : 0 < δ * L := mul_pos hδ hL
    have hLY : 0 ≤ L * (Y - 2 * h) := mul_nonneg hL.le (by linarith)
    nlinarith
  have hbound := radial_square_margin hL hδ
    (radial_depth_le_half hL hh hκ0 hH hσ hδh hdh hd hs hY)
    (by linarith : 2 * h ≤ δ / 2 + Y + u)
    hr hrδ hmargin
  convert hbound using 1; ring

end Capacity
