import Capacity.SpatialDyadicIntegral

/-! A quantitative H1 integral estimate from explicit thickened-volume growth.
The growth condition is a deterministic hypothesis of this analytic lemma. It is not
added to the cleaner model or asserted for its stopped history. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

theorem dyadic_spatial_mass_term_le_geometric {d : ℕ} (hd : 4 ≤ d)
    {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ((2 : ℝ) ^ j * h) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) *
        ((2 : ℝ) ^ (j + 2) * h) ^ ((d : ℝ) / 2) ≤
      ((4 * h) ^ ((d : ℝ) / 2) * h ^ (-(d : ℝ) + 2 / (100 * (d : ℝ)))) *
        ((1 : ℝ) / 2) ^ j := by
  let e := -(d : ℝ) + 2 / (100 * (d : ℝ))
  let q := (d : ℝ) / 2
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hsmall : 2 / (100 * (d : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 100 * (d : ℝ))).mpr
    nlinarith
  have heq : e + q ≤ -1 := by dsimp [e, q]; linarith
  have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have houter : (2 : ℝ) ^ (j + 2) * h = (2 : ℝ) ^ j * (4 * h) := by
    rw [pow_add]
    norm_num
    ring
  change ((2 : ℝ) ^ j * h) ^ e * ((2 : ℝ) ^ (j + 2) * h) ^ q ≤
    ((4 * h) ^ q * h ^ e) * ((1 : ℝ) / 2) ^ j
  calc
    _ = ((4 * h) ^ q * h ^ e) * ((2 : ℝ) ^ j) ^ (e + q) := by
      rw [houter, Real.mul_rpow (by positivity) hh.le,
        Real.mul_rpow (by positivity) (by positivity), Real.rpow_add (by positivity) e q]
      ring
    _ ≤ ((4 * h) ^ q * h ^ e) * ((2 : ℝ) ^ j) ^ (-1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hpow heq) (by positivity)
    _ = _ := by rw [Real.rpow_neg_one, ← inv_pow]; norm_num

/-- Sum the distant annuli separately, so a zero near mass removes the temporal term. -/
theorem spatial_dyadic_tail_le_of_volume_growth {d : ℕ} (hd : 4 ≤ d)
    (C : ℝ) (u : Space d) (F : Set (Space d)) {S h M : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M)
    (hmass : ∀ ρ : ℝ, h ≤ ρ → volume (F ∩ ball u ρ) ≤
      ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    (∑' j : ℕ, (ENNReal.ofReal C *
      (ENNReal.ofReal ((2 : ℝ) ^ j * h)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) *
        volume (ball (0 : Space d) S)) * volume (F ∩ ball u ((2 : ℝ) ^ (j + 2) * h))) ≤
      (ENNReal.ofReal C * volume (ball (0 : Space d) S) * ENNReal.ofReal M) *
        (2 * ENNReal.ofReal ((4 * h) ^ ((d : ℝ) / 2) *
          h ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))))) := by
  let K := ENNReal.ofReal C * volume (ball (0 : Space d) S) * ENNReal.ofReal M
  let D := (4 * h) ^ ((d : ℝ) / 2) * h ^ (-(d : ℝ) + 2 / (100 * (d : ℝ)))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hfar (j : ℕ) : (ENNReal.ofReal C *
        (ENNReal.ofReal ((2 : ℝ) ^ j * h)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) *
          volume (ball (0 : Space d) S)) * volume (F ∩ ball u ((2 : ℝ) ^ (j + 2) * h)) ≤
      (K * ENNReal.ofReal D) * ((1 : ℝ≥0∞) / 2) ^ j := by
    have hpow : 1 ≤ (2 : ℝ) ^ (j + 2) := one_le_pow₀ (by norm_num)
    have hρ : h ≤ (2 : ℝ) ^ (j + 2) * h := by nlinarith
    calc
      _ ≤ (ENNReal.ofReal C *
          (ENNReal.ofReal ((2 : ℝ) ^ j * h)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) *
            volume (ball (0 : Space d) S)) *
          ENNReal.ofReal (M * ((2 : ℝ) ^ (j + 2) * h) ^ ((d : ℝ) / 2)) :=
        mul_le_mul_right (hmass _ hρ) _
      _ = K * ENNReal.ofReal (((2 : ℝ) ^ j * h) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) *
          ((2 : ℝ) ^ (j + 2) * h) ^ ((d : ℝ) / 2)) := by
        dsimp [K]
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_mul hM,
          ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 : ℝ) ^ j * h) ^
            (-(d : ℝ) + 2 / (100 * (d : ℝ))))]
        ring
      _ ≤ K * ENNReal.ofReal (D * ((1 : ℝ) / 2) ^ j) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal (dyadic_spatial_mass_term_le_geometric hd hh j)) K
      _ = _ := by
        rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
  have hsum : (∑' j : ℕ, (K * ENNReal.ofReal D) * ((1 : ℝ≥0∞) / 2) ^ j) =
      K * ENNReal.ofReal D * 2 := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    norm_num
  exact (ENNReal.tsum_le_tsum hfar).trans_eq (hsum.trans (by dsimp [K, D]; ring))

/-- The dyadic spatial tail is summable with a factor two, uniformly in d>=4.
The near and far contributions remain explicit so early remote times can use zero near mass. -/
theorem spatialBallAverage_integral_le_of_volume_growth {d t : ℕ} (hd : 4 ≤ d)
    (C : ℝ) (u : Space d) (F : Set (Space d)) {S h M : ℝ}
    (hh : 0 < h) (hS : S ≤ h) (hM : 0 ≤ M)
    (hmass : ∀ ρ : ℝ, h ≤ ρ → volume (F ∩ ball u ρ) ≤
      ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    (∫⁻ z in F, spatialBallAverage d t C u S z) ≤
      (ENNReal.ofReal C * volume (ball (0 : Space d) S) * ENNReal.ofReal M) *
        (ENNReal.ofReal ((2 * h) ^ ((d : ℝ) / 2) * timeDecay d t) +
          2 * ENNReal.ofReal ((4 * h) ^ ((d : ℝ) / 2) *
            h ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))))) := by
  let K := ENNReal.ofReal C * volume (ball (0 : Space d) S) * ENNReal.ofReal M
  let D := (4 * h) ^ ((d : ℝ) / 2) * h ^ (-(d : ℝ) + 2 / (100 * (d : ℝ)))
  have hnear : (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t) *
        volume (ball (0 : Space d) S)) * volume (F ∩ ball u (2 * h)) ≤
      K * ENNReal.ofReal ((2 * h) ^ ((d : ℝ) / 2) * timeDecay d t) := by
    calc
      _ ≤ (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t) *
          volume (ball (0 : Space d) S)) * ENNReal.ofReal (M * (2 * h) ^ ((d : ℝ) / 2)) :=
        mul_le_mul_right (hmass _ (by linarith)) _
      _ = _ := by
        dsimp [K]
        rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * h) ^ ((d : ℝ) / 2))]
        ring
  apply (spatialBallAverage_integral_le_dyadic (by omega) C u F hh hS).trans
  calc
    _ ≤ K * ENNReal.ofReal ((2 * h) ^ ((d : ℝ) / 2) * timeDecay d t) +
        K * (2 * ENNReal.ofReal D) :=
      add_le_add hnear (spatial_dyadic_tail_le_of_volume_growth hd C u F hh hM hmass)
    _ = _ := by dsimp [K, D]; ring

end Capacity
