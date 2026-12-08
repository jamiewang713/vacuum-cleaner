import Capacity.SpatialShellBound
import Mathlib.Analysis.SpecificLimits.Basic

/-! Sum H1's spatial contribution over the actual thickened mass in distant balls.
The first bound has no mass-growth premise. The second identifies a sufficient deterministic
growth condition; this file does not assert that the stopped history satisfies that condition.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

def spatialBallAverage (d t : ℕ) (C : ℝ) (u : Space d) (S : ℝ) (z : Space d) : ℝ≥0∞ :=
  ∫⁻ w in ball z S, ENNReal.ofReal C * spatialTransitionKernel d t u w

theorem spatialBallAverage_le_time {d t : ℕ} (C : ℝ) (u z : Space d) (S : ℝ) :
    spatialBallAverage d t C u S z ≤
      ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t) * volume (ball (0 : Space d) S) := by
  calc
    _ ≤ ∫⁻ _w in ball z S, ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t) := by
      apply lintegral_mono
      intro w
      exact mul_le_mul_right (min_le_left _ _) _
    _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ, volume_ball_center_eq z S]

theorem spatialBallAverage_le_dist {d t : ℕ} (hd : 0 < d)
    (C : ℝ) (u z : Space d) {S b : ℝ} (hb : 0 < b)
    (hS : S ≤ b) (hz : 2 * b ≤ dist z u) :
    spatialBallAverage d t C u S z ≤
      ENNReal.ofReal C * (ENNReal.ofReal b) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) *
        volume (ball (0 : Space d) S) := by
  calc
    _ ≤ ∫⁻ _w in ball z S,
        ENNReal.ofReal C * (ENNReal.ofReal b) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) := by
      apply setLIntegral_mono measurable_const
      intro w hw
      have hwsep : b ≤ dist w u := by
        have hwz := mem_ball.mp hw
        have htri := dist_triangle z w u
        rw [dist_comm z w] at htri
        linarith
      exact mul_le_mul_right ((spatialTransitionKernel_le_of_dist hd u w hb hwsep).trans
        (min_le_right _ _)) _
    _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ, volume_ball_center_eq z S]

/-- The infinite sum uses only masses of the original set F in centered balls.
No thickening of a shell or regularity assumption on F is introduced. -/
theorem spatialBallAverage_integral_le_dyadic {d t : ℕ} (hd : 0 < d)
    (C : ℝ) (u : Space d) (F : Set (Space d)) {S h : ℝ} (hh : 0 < h) (hS : S ≤ h) :
    (∫⁻ z in F, spatialBallAverage d t C u S z) ≤
      (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t) * volume (ball (0 : Space d) S)) *
          volume (F ∩ ball u (2 * h)) +
      ∑' j : ℕ, (ENNReal.ofReal C *
        (ENNReal.ofReal ((2 : ℝ) ^ j * h)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) *
          volume (ball (0 : Space d) S)) * volume (F ∩ ball u ((2 : ℝ) ^ (j + 2) * h)) := by
  let f := spatialBallAverage d t C u S
  let near := F ∩ ball u (2 * h)
  let shell (j : ℕ) := (F ∩ ball u ((2 : ℝ) ^ (j + 2) * h)) \
    ball u ((2 : ℝ) ^ (j + 1) * h)
  have hcover : F ⊆ near ∪ ⋃ j : ℕ, shell j := by
    intro z hz
    by_cases hnear : dist z u < 2 * h
    · exact Or.inl ⟨hz, hnear⟩
    · have hratio : 1 ≤ dist z u / (2 * h) := by
        apply (le_div_iff₀ (by positivity : 0 < 2 * h)).mpr
        simpa only [one_mul] using le_of_not_gt hnear
      obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
      have hlo := (le_div_iff₀ (by positivity : 0 < 2 * h)).mp hjlo
      have hhi := (div_lt_iff₀ (by positivity : 0 < 2 * h)).mp hjhi
      apply Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)
      refine ⟨⟨hz, ?_⟩, ?_⟩
      · change dist z u < (2 : ℝ) ^ (j + 2) * h
        simpa only [pow_succ, mul_assoc] using hhi
      · change ¬ dist z u < (2 : ℝ) ^ (j + 1) * h
        apply not_lt.mpr
        simpa only [pow_succ, mul_assoc] using hlo
  have hnear : (∫⁻ z in near, f z) ≤
      (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t) * volume (ball (0 : Space d) S)) *
        volume near := by
    calc
      _ ≤ ∫⁻ _z in near, ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t) *
          volume (ball (0 : Space d) S) :=
        lintegral_mono (fun z => spatialBallAverage_le_time C u z S)
      _ = _ := by simp
  have hshell (j : ℕ) : (∫⁻ z in shell j, f z) ≤
      (ENNReal.ofReal C *
        (ENNReal.ofReal ((2 : ℝ) ^ j * h)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) *
          volume (ball (0 : Space d) S)) * volume (F ∩ ball u ((2 : ℝ) ^ (j + 2) * h)) := by
    let K := ENNReal.ofReal C *
      (ENNReal.ofReal ((2 : ℝ) ^ j * h)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) *
        volume (ball (0 : Space d) S)
    have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hgeom : h ≤ (2 : ℝ) ^ j * h := by nlinarith
    calc
      _ ≤ ∫⁻ _z in shell j, K := by
        apply setLIntegral_mono measurable_const
        intro z hz
        have hdist : 2 * ((2 : ℝ) ^ j * h) ≤ dist z u := by
          have hh' : ¬ dist z u < (2 : ℝ) ^ (j + 1) * h := hz.2
          simpa only [pow_succ, mul_assoc, mul_comm (2 : ℝ)] using le_of_not_gt hh'
        exact spatialBallAverage_le_dist hd C u z (by positivity) (hS.trans hgeom) hdist
      _ = K * volume (shell j) := by simp
      _ ≤ _ := mul_le_mul_right (measure_mono sdiff_subset) K
  calc
    _ ≤ ∫⁻ z in near ∪ ⋃ j : ℕ, shell j, f z :=
      lintegral_mono' (Measure.restrict_mono hcover le_rfl) le_rfl
    _ ≤ (∫⁻ z in near, f z) + ∫⁻ z in ⋃ j : ℕ, shell j, f z := lintegral_union_le _ _ _
    _ ≤ (∫⁻ z in near, f z) + ∑' j : ℕ, ∫⁻ z in shell j, f z :=
      add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ ≤ _ := add_le_add hnear (ENNReal.tsum_le_tsum hshell)

end Capacity
