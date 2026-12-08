import Capacity.EscapeGeometry
import Capacity.Scales
import Capacity.ThickenedRelaxation

/-! Direct volume control in dimensions four through seven.

The square-root-volume threshold already puts the local volume power below the main
threshold in these dimensions. This is a deterministic consequence of the retained
thickened criterion, not a new assumption on the main theorem. Applicability to the actual
stopped history, including the first-heavy-time boundary, remains a stochastic proof task.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Parameters

theorem inductionMinRadius_le_localRadius {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) : inductionMinRadius d ≤ p.r := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hpow5 : (1024 : ℝ) ≤ (d : ℝ) ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hd4 5
    norm_num at h
    exact h
  have hpow6 : 600 * (d : ℝ) ≤ (d : ℝ) ^ 6 := by
    have h := mul_le_mul_of_nonneg_right hpow5 hd0
    nlinarith
  have hexp := Real.pow_div_factorial_le_exp ((d : ℝ) ^ 2) (sq_nonneg (d : ℝ)) 3
  norm_num at hexp
  have hsqrt : Real.sqrt d ≤ (d : ℝ) := by
    have := Real.sq_sqrt hd0
    have := Real.sqrt_nonneg (d : ℝ)
    nlinarith
  unfold inductionMinRadius
  nlinarith [hp.2.2.1]

theorem localVolume_le_sqrt_ball_of_nonheavy {d : ℕ} (p : Parameters d)
    (A : Set (Space d))
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x p.r) :
    p.localVolume A ≤ Real.sqrt ((volume (ball p.x p.r)).toReal) := by
  have h := unthickened_volume_lt_of_not_heavy hn
  unfold inductionHeavyThreshold at h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hreal
  simpa only [localVolume, localBall, volume_ball_center_eq p.x p.r] using hreal

theorem volumeExponent_le_five_sevenths {d : ℕ} (p : Parameters d)
    (hdlow : 3 < d) (hdhigh : d ≤ 7) : p.volumeExponent ≤ (5 / 7 : ℝ) := by
  have hd3 : (3 : ℝ) < d := by exact_mod_cast hdlow
  have hd7 : (d : ℝ) ≤ 7 := by exact_mod_cast hdhigh
  have hden : 0 < (d : ℝ) - 2 * (1 / (100 * (d : ℝ))) := by
    have := alpha_gt_one hd3
    linarith
  have hξ : 0 ≤ 1 / (100 * (d : ℝ)) := by positivity
  have hfrac : (2 / 7 : ℝ) ≤ 2 / ((d : ℝ) - 2 * (1 / (100 * (d : ℝ)))) := by
    apply (le_div_iff₀ hden).2
    linarith
  unfold volumeExponent xi
  linarith

theorem localVolume_power_le_of_nonheavy_small_dimension {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : d ≤ 7) (A : Set (Space d))
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x p.r) :
    p.localVolume A ^ p.volumeExponent ≤ 8 * p.r ^ (5 / 2 : ℝ) := by
  have hr := (p.admissible_scale_bounds hp).1
  have hr0 : 0 ≤ p.r := by linarith
  have hb : 1 ≤ 2 * p.r := by linarith
  have hball : (volume (ball p.x p.r)).toReal ≤ (2 * p.r) ^ d := by
    simpa only [localVolume, univ_inter, localBall] using p.localVolume_le_cube hr0 univ
  have hU : p.localVolume A ≤ (2 * p.r) ^ (7 / 2 : ℝ) := by
    calc
      _ ≤ Real.sqrt ((volume (ball p.x p.r)).toReal) :=
        p.localVolume_le_sqrt_ball_of_nonheavy A hn
      _ ≤ Real.sqrt ((2 * p.r) ^ d) := Real.sqrt_le_sqrt hball
      _ ≤ Real.sqrt ((2 * p.r) ^ (7 : ℕ)) :=
        Real.sqrt_le_sqrt (pow_le_pow_right₀ hb hd)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * p.r)]
        norm_num
  have hβ0 : 0 ≤ p.volumeExponent := by
    exact (capacity_exponent_pos (by exact_mod_cast hp.1)).le
  have hβ := p.volumeExponent_le_five_sevenths hp.1 hd
  have hpow : p.localVolume A ^ p.volumeExponent ≤ (2 * p.r) ^ (5 / 2 : ℝ) := by
    calc
      _ ≤ ((2 * p.r) ^ (7 / 2 : ℝ)) ^ p.volumeExponent :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hU hβ0
      _ ≤ ((2 * p.r) ^ (7 / 2 : ℝ)) ^ (5 / 7 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hb (by norm_num)) hβ
      _ = _ := by
        rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * p.r)]
        norm_num
  have htwo : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 8 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (5 / 2 : ℝ) ≤ (3 : ℕ))
    norm_num at this
    exact this
  calc
    _ ≤ (2 * p.r) ^ (5 / 2 : ℝ) := hpow
    _ = (2 : ℝ) ^ (5 / 2 : ℝ) * p.r ^ (5 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hr0
    _ ≤ _ := mul_le_mul_of_nonneg_right htwo (by positivity)

theorem rpow_five_halves_le_capacity_scale {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) :
    p.r ^ (5 / 2 : ℝ) ≤ p.r ^ 2 * p.L ^ ((d : ℝ) + (101 / 100 : ℝ)) *
      Real.log p.T ^ 6 := by
  obtain ⟨hr, _, hlog, _⟩ := p.admissible_scale_bounds hp
  have hrpos : 0 < p.r := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by have := hp.1; omega : 0 < d)
  have hL : p.r ^ (1 / 2 : ℝ) ≤ p.L ^ ((d : ℝ) + (101 / 100 : ℝ)) := by
    unfold L
    rw [← Real.rpow_mul hrpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hr
    rw [show 1 / (2 * (d : ℝ)) * ((d : ℝ) + 101 / 100) =
      ((d : ℝ) + 101 / 100) / (2 * (d : ℝ)) by ring]
    apply (le_div_iff₀ (show 0 < 2 * (d : ℝ) by positivity)).2
    linarith
  have hrpow : p.r ^ (5 / 2 : ℝ) = p.r ^ 2 * p.r ^ (1 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hrpos, Real.rpow_natCast]
  rw [hrpow]
  have hfirst := mul_le_mul_of_nonneg_left hL (sq_nonneg p.r)
  exact hfirst.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog))

/-- The volume bad event is impossible for a non-heavy local ball in d <= 7. -/
theorem volume_power_le_threshold_of_nonheavy_small_dimension {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : d ≤ 7) (A : Set (Space d))
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x p.r) :
    p.localVolume A ^ p.volumeExponent ≤ p.capacityThreshold 8 := by
  have h := p.localVolume_power_le_of_nonheavy_small_dimension hp hd A hn
  have hscale := mul_le_mul_of_nonneg_left (p.rpow_five_halves_le_capacity_scale hp)
    (by norm_num : (0 : ℝ) ≤ 8)
  calc
    _ ≤ 8 * (p.r ^ 2 * p.L ^ ((d : ℝ) + (101 / 100 : ℝ)) * Real.log p.T ^ 6) :=
      h.trans hscale
    _ = _ := by unfold capacityThreshold; ring

/-- The original volume bad event can only occur in a heavy local ball in d <= 7.
No probability estimate for that heavy event is assumed or asserted here. -/
theorem volume_bad_event_subset_heavy_small_dimension {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : d ≤ 7) {Ω : Type*}
    (history : Ω → Set (Space d)) :
    {ω | 0 < p.localVolume (history ω) ∧
      p.capacityThreshold 8 < p.localVolume (history ω) ^ p.volumeExponent} ⊆
    {ω | HeavyIn (inductionHeavyThreshold d) (history ω) p.x p.r} := by
  intro ω hω
  by_contra hn
  exact (not_lt_of_ge
    (p.volume_power_le_threshold_of_nonheavy_small_dimension hp hd (history ω) hn)) hω.2

theorem volume_power_le_threshold_of_thickRelaxed_small_dimension {d : ℕ}
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : d ≤ 7) (A : Set (Space d))
    (hrel : ThickLocallyRelaxed A p.x p.r) :
    p.localVolume A ^ p.volumeExponent ≤ p.capacityThreshold 8 :=
  p.volume_power_le_threshold_of_nonheavy_small_dimension hp hd A
    (hrel p.r (p.inductionMinRadius_le_localRadius hp) le_rfl)

end Capacity.Parameters
