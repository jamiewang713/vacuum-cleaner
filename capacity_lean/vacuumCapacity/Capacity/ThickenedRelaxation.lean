import Capacity.ThickenedHeaviness

/-! The current small-radius convention: thickened heaviness is retained in H2,
with tests starting at 100 sqrt(d). This file defines the convention and proves its
deterministic fresh-volume consequence. It does not assert the stochastic H2 input.
H2Consistency proves that a fixed cutoff still cannot support uniform H2 at all scales. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

def inductionMinRadius (d : ℕ) : ℝ := 100 * Real.sqrt d

def inductionHeavyThreshold (d : ℕ) (ρ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt ((volume (ball (0 : Space d) ρ)).toReal))

def ThickRelaxedFrom {d : ℕ} (lower upper : ℝ) (A : Set (Space d)) (z : Space d) : Prop :=
  ∀ ρ, lower ≤ ρ → ρ ≤ upper → ¬ HeavyIn (inductionHeavyThreshold d) A z ρ

def ThickLocallyRelaxed {d : ℕ} (A : Set (Space d)) (z : Space d) (r : ℝ) : Prop :=
  ThickRelaxedFrom (inductionMinRadius d) r A z

theorem sqrt_dim_lt_inductionMinRadius {d : ℕ} (hd : 0 < d) :
    Real.sqrt d < inductionMinRadius d := by
  have hpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  unfold inductionMinRadius
  linarith

theorem thickRelaxedFrom_mono_cutoff {d : ℕ} {a b r : ℝ} (hab : a ≤ b)
    {A : Set (Space d)} {z : Space d} (h : ThickRelaxedFrom a r A z) :
    ThickRelaxedFrom b r A z := by
  intro ρ hb hr
  exact h ρ (hab.trans hb) hr

theorem thickLocallyRelaxed_mono_radius {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {A : Set (Space d)} {z : Space d} (h : ThickLocallyRelaxed A z b) :
    ThickLocallyRelaxed A z a := by
  intro ρ hρ ha
  exact h ρ hρ (ha.trans hab)

theorem cube100_subset_induction_ball {d : ℕ} (hd : 0 < d) (z : Space d) :
    closedCube z 100 ⊆ ball z (inductionMinRadius d) := by
  intro w hw
  have hsum : (∑ i : Fin d, dist (w i) (z i) ^ 2) ≤ 2500 * (d : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin d, (2500 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.dist_eq]
        have hi := hw i
        have habs := abs_nonneg (w i - z i)
        change |w i - z i| ≤ 100 / 2 at hi
        nlinarith
      _ = _ := by simp; ring
  rw [← PiLp.dist_sq_eq_of_L2] at hsum
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt := Real.sq_sqrt hdreal.le
  have hsqrtpos := Real.sqrt_pos.mpr hdreal
  have hdist := dist_nonneg (x := w) (y := z)
  change dist w z < 100 * Real.sqrt d
  nlinarith

theorem four_le_volume_tested_ball {d : ℕ} (hd : 0 < d) (z : Space d)
    {ρ : ℝ} (hρ : inductionMinRadius d ≤ ρ) :
    (4 : ℝ≥0∞) ≤ volume (ball z ρ) := by
  have hcube : volume (closedCube z 100) ≤ volume (ball z ρ) :=
    measure_mono ((cube100_subset_induction_ball hd z).trans (ball_subset_ball hρ))
  rw [closedCube_volume z (by norm_num)] at hcube
  have hpow : (100 : ℝ) ≤ (100 : ℝ) ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 100) hd
  have hnum : (4 : ℝ≥0∞) ≤ ENNReal.ofReal ((100 : ℝ) ^ d) := by
    exact_mod_cast ENNReal.ofReal_le_ofReal (show (4 : ℝ) ≤ (100 : ℝ) ^ d by linarith)
  exact hnum.trans hcube

theorem inductionHeavyThreshold_le_half_volume {d : ℕ} (hd : 0 < d)
    {ρ : ℝ} (hρ : inductionMinRadius d ≤ ρ) (z : Space d) :
    inductionHeavyThreshold d ρ ≤ volume (ball z ρ) / 2 := by
  rw [volume_ball_center_eq z ρ]
  let V := volume (ball (0 : Space d) ρ)
  have hVfin : V ≠ ∞ := measure_ball_lt_top.ne
  have hV4 : 4 ≤ V.toReal := by
    have h := ENNReal.toReal_mono hVfin (four_le_volume_tested_ball hd 0 hρ)
    simpa using h
  have hsqrt := Real.sq_sqrt (show 0 ≤ V.toReal from ENNReal.toReal_nonneg)
  have hsqrt0 := Real.sqrt_nonneg V.toReal
  have hsqrt2 : 2 ≤ Real.sqrt V.toReal := by nlinarith
  have hhalf : Real.sqrt V.toReal ≤ V.toReal / 2 := by
    nlinarith [mul_nonneg hsqrt0 (sub_nonneg.mpr hsqrt2)]
  apply (ENNReal.ofReal_le_iff_le_toReal (by finiteness : V / 2 ≠ ∞)).2
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using hhalf

theorem ThickLocallyRelaxed.fresh_volume {d : ℕ} (hd : 0 < d)
    {A : Set (Space d)} {z : Space d} {r ρ : ℝ} (h : ThickLocallyRelaxed A z r)
    (hρ : inductionMinRadius d ≤ ρ) (hρr : ρ ≤ r) :
    volume (ball z ρ) / 2 ≤ volume (ball z ρ \ A) :=
  fresh_volume_half_le_of_not_heavy (h ρ hρ hρr)
    (inductionHeavyThreshold_le_half_volume hd hρ z)

theorem ThickLocallyRelaxed.thickened_fresh_volume {d : ℕ} (hd : 0 < d)
    {A : Set (Space d)} {z : Space d} {r ρ : ℝ} (h : ThickLocallyRelaxed A z r)
    (hρ : inductionMinRadius d ≤ ρ) (hρr : ρ ≤ r) :
    volume (ball z ρ) / 2 ≤ volume (ball z ρ \ cthickening (Real.sqrt d) A) :=
  thickened_fresh_volume_half_le_of_not_heavy (h ρ hρ hρr)
    (inductionHeavyThreshold_le_half_volume hd hρ z)

end Capacity
