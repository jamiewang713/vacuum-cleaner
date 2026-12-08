import Capacity.DimensionFour

/-! Geometric compatibility of the two late escape conditions.

The original scale range permits the late inner ball to lie inside the forbidden local ball.
This makes the escape event empty, independently of the obstacle or the path law. These lemmas
identify cases that a proof of the original main theorem must handle without a positive
capacity-volume comparison; they do not impose a new geometric assumption on that theorem.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Parameters

theorem admissible_scale_bounds {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    1 ≤ p.r ∧ 1 ≤ p.L ∧ 1 ≤ Real.log p.T ∧ 4 ≤ p.R ^ 2 := by
  have hd : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hdcube : (64 : ℝ) ≤ (d : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hd 3
    norm_num at h
    exact h
  have hr : 1 ≤ p.r :=
    (Real.one_le_exp (sq_nonneg (d : ℝ))).trans hp.2.2.1
  have hL : 1 ≤ p.L := (Real.one_le_exp (by positivity : 0 ≤ (d : ℝ) / 2)).trans
    (p.exp_half_dim_le_L hp)
  have hlog : 1 ≤ Real.log p.T := by
    have he : Real.exp 1 ≤ p.T :=
      (Real.exp_le_exp.mpr (by linarith)).trans hp.2.1.le
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hT : 16 ≤ p.T := by
    have := Real.add_one_le_exp ((d : ℝ) ^ 3)
    linarith [hp.2.1]
  have hR : 4 ≤ p.R ^ 2 := by
    unfold R
    rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ p.T)]
    norm_num
    linarith
  exact ⟨hr, hL, hlog, hR⟩

theorem escapeEvent_empty_of_incompatible_balls {d : ℕ} (p : Parameters d)
    (hballs : p.innerBall ⊆ p.enlargedBall)
    (htime : ∃ n : ℕ, p.R ^ 2 ≤ (n : ℝ) ∧ 40 * p.r ^ 2 ≤ (n : ℝ) ∧
      (n : ℝ) ≤ 2 * p.R ^ 2) (E : Set (Space d)) : p.escapeEvent E = ∅ := by
  obtain ⟨n, hlate, hlocal, hend⟩ := htime
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v hv
  exact hv.2.2.1 n hlocal hend (hballs (hv.2.2.2 n hlate hend))

theorem centered_maximal_scale_incompatible {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hdlow : 5 ≤ d) (hdhigh : d ≤ 7)
    (hx : p.x = 0) (hr : p.r = p.R / d) :
    p.innerBall ⊆ p.enlargedBall ∧
      ∃ n : ℕ, p.R ^ 2 ≤ (n : ℝ) ∧ 40 * p.r ^ 2 ≤ (n : ℝ) ∧
        (n : ℝ) ≤ 2 * p.R ^ 2 := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hdlow
  have hd7 : (d : ℝ) ≤ 7 := by exact_mod_cast hdhigh
  have hdpos : (0 : ℝ) < d := by linarith
  have hR0 : 0 ≤ p.R := by unfold R; positivity
  have hR4 := (p.admissible_scale_bounds hp).2.2.2
  have hradius : (1 - 4 / (d : ℝ)) * p.R ≤ 3 * p.r := by
    rw [hr]
    have hcoef : 1 - 4 / (d : ℝ) ≤ 3 / d := by
      apply (le_div_iff₀ hdpos).2
      field_simp
      linarith
    calc
      _ ≤ (3 / (d : ℝ)) * p.R := mul_le_mul_of_nonneg_right hcoef hR0
      _ = _ := by ring
  have hballs : p.innerBall ⊆ p.enlargedBall := by
    simpa only [innerBall, enlargedBall, hx] using ball_subset_ball hradius
  have hlocal : 40 * p.r ^ 2 ≤ (8 / 5 : ℝ) * p.R ^ 2 := by
    rw [hr, div_pow]
    have hd2 : (25 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hmul : 40 * p.R ^ 2 / (d : ℝ) ^ 2 ≤ (8 / 5 : ℝ) * p.R ^ 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hdpos)).2
      nlinarith [mul_nonneg (sq_nonneg p.R) (sub_nonneg.mpr hd2)]
    simpa only [mul_div_assoc] using hmul
  refine ⟨hballs, ⌈(8 / 5 : ℝ) * p.R ^ 2⌉₊, ?_, ?_, ?_⟩
  · have := Nat.le_ceil ((8 / 5 : ℝ) * p.R ^ 2)
    linarith
  · exact hlocal.trans (Nat.le_ceil _)
  · have := Nat.ceil_lt_add_one (show 0 ≤ (8 / 5 : ℝ) * p.R ^ 2 by positivity)
    linarith

theorem annularCapacity_zero_centered_maximal_scale {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hdlow : 5 ≤ d) (hdhigh : d ≤ 7)
    (hx : p.x = 0) (hr : p.r = p.R / d) (law : FreshLaw d) (A : Set (Space d)) :
    p.annularCapacity law A = 0 := by
  classical
  obtain ⟨hballs, htime⟩ := p.centered_maximal_scale_incompatible hp hdlow hdhigh hx hr
  simp [annularCapacity, escapeWeight, p.escapeEvent_empty_of_incompatible_balls hballs htime]

end Capacity.Parameters
