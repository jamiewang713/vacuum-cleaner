import Capacity.ShortExcursionNumerical
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-! Deterministic dimension estimates for the corrected short time scale. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace Capacity

theorem sqrt_exponential_error_tendsto (m : ℕ) (B : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ m * Real.exp (B * Real.sqrt d - b * d))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℕ => (d : ℝ) ^ m * Real.exp (-(b / 2) * d))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) (b / 2)
      (by positivity)).comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Filter.Eventually.of_forall (fun d => by positivity)) _ hlim
  filter_upwards [hs.eventually_ge_atTop (2 * |B| / b)] with d hd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h := (div_le_iff₀ hb).mp hd
  have hm := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (d : ℝ))
  have hh := mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg (d : ℝ))
  have hid : Real.sqrt d * b * Real.sqrt d = b * (d : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [hid] at hm
  linarith

def shortScaleRadius (d : ℕ) : ℝ := Real.exp (Real.sqrt d)

theorem shortScaleRadius_pos (d : ℕ) : 0 < shortScaleRadius d := Real.exp_pos _

def shortScaleErrorEnvelope (d : ℕ) : ℝ :=
  Real.exp (2 * Real.sqrt d) * (5 : ℝ) ^ d * Real.exp (-4 * d) +
    2 * Real.exp (2 * Real.sqrt d - d) +
    (d : ℝ) * Real.exp (4 * Real.sqrt d) * (Real.sqrt 3 / 2) ^ d

theorem shortScaleErrorEnvelope_nonneg (d : ℕ) : 0 ≤ shortScaleErrorEnvelope d := by
  unfold shortScaleErrorEnvelope; positivity

theorem shortScaleErrorEnvelope_scaled_tendsto :
    Tendsto (fun d : ℕ => shortScaleRadius d * shortScaleErrorEnvelope d) atTop (𝓝 0) := by
  have h5 : Real.log 5 < 4 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1)
    linarith
  have hbpos : 0 < Real.sqrt 3 / 2 := by positivity
  have hblt : Real.sqrt 3 / 2 < 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h1 := sqrt_exponential_error_tendsto 0 3 (sub_pos.mpr h5)
  have h2 := (sqrt_exponential_error_tendsto 0 3 (by norm_num : (0 : ℝ) < 1)).const_mul 2
  have h3 := sqrt_exponential_error_tendsto 1 5 (neg_pos.mpr (Real.log_neg hbpos hblt))
  convert (h1.add h2).add h3 using 1
  · funext d
    simp only [shortScaleRadius, shortScaleErrorEnvelope, pow_zero, pow_one, one_mul]
    have hpow5 : (5 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 5) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    have hpowb : (Real.sqrt 3 / 2) ^ d = Real.exp ((d : ℝ) * Real.log (Real.sqrt 3 / 2)) := by
      rw [Real.exp_nat_mul, Real.exp_log hbpos]
    rw [hpow5, hpowb]
    simp only [mul_add]
    congr 1
    · congr 1
      · rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      · rw [show Real.exp (Real.sqrt d) * (2 * Real.exp (2 * Real.sqrt d - d)) =
            2 * (Real.exp (Real.sqrt d) * Real.exp (2 * Real.sqrt d - d)) by ring,
          ← Real.exp_add]
        congr 2; ring
    · rw [show Real.exp (Real.sqrt d) * ((d : ℝ) * Real.exp (4 * Real.sqrt d) *
          Real.exp ((d : ℝ) * Real.log (Real.sqrt 3 / 2))) =
          (d : ℝ) * (Real.exp (Real.sqrt d) * Real.exp (4 * Real.sqrt d) *
            Real.exp ((d : ℝ) * Real.log (Real.sqrt 3 / 2))) by ring,
        ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
  · simp

theorem shortScaleDepth_tendsto :
    Tendsto (fun d : ℕ => shortScaleRadius d / d) atTop atTop := by
  have h := (Real.tendsto_exp_div_pow_atTop 2).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, Real.sq_sqrt (Nat.cast_nonneg _), shortScaleRadius] using h

theorem shortScale_time_upper {d n : ℕ} (hd : 1 ≤ d)
    (hn : (n : ℝ) ≤ (shortScaleRadius d / d) ^ 2) :
    (n : ℝ) ≤ Real.exp (2 * Real.sqrt d) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h := div_le_self (shortScaleRadius_pos d).le hdR
  have hp := hn.trans (pow_le_pow_left₀
    (div_nonneg (shortScaleRadius_pos d).le (Nat.cast_nonneg d)) h 2)
  simpa only [shortScaleRadius, ← Real.exp_nat_mul, Nat.cast_ofNat] using hp

theorem shortScale_errors_le_envelope {d n : ℕ} {ρ : ℝ}
    (hn : (n : ℝ) ≤ Real.exp (2 * Real.sqrt d))
    (hvol : volume (ball (0 : Space d) ρ) = d) :
    shortEnvelopeCost d n 32 ρ + finiteComparisonError d n ρ ≤
      ENNReal.ofReal (shortScaleErrorEnvelope d) := by
  have hnE : (n : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 * Real.sqrt d)) := by
    simpa using ENNReal.ofReal_le_ofReal hn
  have hc : (n.choose 2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (4 * Real.sqrt d)) := by
    have hcn : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow n 2
    have hp := hcn.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2)
    rw [← Real.exp_nat_mul] at hp
    simp only [Nat.cast_ofNat] at hp
    have hh : (2 : ℝ) * (2 * Real.sqrt d) = 4 * Real.sqrt d := by ring
    rw [hh] at hp
    simpa using ENNReal.ofReal_le_ofReal hp
  have hexp : Real.exp (2 * Real.sqrt d - d) =
      Real.exp (2 * Real.sqrt d) * Real.exp (-(d : ℝ)) := by rw [sub_eq_add_neg, Real.exp_add]
  unfold shortEnvelopeCost shortLongJumpCost finiteComparisonError shortScaleErrorEnvelope
  rw [hvol, ENNReal.toReal_natCast]
  simp only [show -32 * (d : ℝ) / 8 = -4 * d by ring, hexp]
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (2 * Real.sqrt d)) * 5 ^ d * ENNReal.ofReal (Real.exp (-4 * d)) +
        ENNReal.ofReal (Real.exp (2 * Real.sqrt d)) * ENNReal.ofReal (Real.exp (-(d : ℝ))) +
        (ENNReal.ofReal (Real.exp (4 * Real.sqrt d)) *
          (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * d) +
          ENNReal.ofReal (Real.exp (2 * Real.sqrt d)) * ENNReal.ofReal (Real.exp (-(d : ℝ)))) := by
      gcongr
    _ = _ := by ring

theorem block_endpoint_threshold {L n : ℕ} {a B c0 : ℝ}
    (hL : 0 < L) (hn : 2 * L ≤ n) (ha : 0 < a) (hB : 0 ≤ B) (hc0 : 0 < c0)
    (htime : a ^ 2 / 2 ≤ (n : ℝ)) (hsize : 8 * B ^ 2 ≤ (L : ℝ) * c0) :
    B * a ≤ (L : ℝ) * Real.sqrt (((n / L : ℕ) : ℝ) * c0 / 2) := by
  have hq : 0 < n / L := Nat.div_pos (by omega) hL
  have hq1 : (1 : ℝ) ≤ (n / L : ℕ) := by exact_mod_cast hq
  have hrem := Nat.mod_lt n hL
  have hid := Nat.div_add_mod n L
  have hnq : n ≤ 2 * L * (n / L) := by
    have hmul : L ≤ L * (n / L) := by nlinarith
    nlinarith
  have hnqR : (n : ℝ) ≤ 2 * (L : ℝ) * ((n / L : ℕ) : ℝ) := by exact_mod_cast hnq
  have ha2 : a ^ 2 ≤ 4 * (L : ℝ) * ((n / L : ℕ) : ℝ) := by linarith
  have h1 := mul_le_mul_of_nonneg_left ha2 (sq_nonneg B)
  have h2 := mul_le_mul_of_nonneg_right hsize
    (by positivity : 0 ≤ (L : ℝ) * ((n / L : ℕ) : ℝ) / 2)
  have hs := Real.sq_sqrt (by positivity : 0 ≤ ((n / L : ℕ) : ℝ) * c0 / 2)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, hs]
  nlinarith

end Capacity
