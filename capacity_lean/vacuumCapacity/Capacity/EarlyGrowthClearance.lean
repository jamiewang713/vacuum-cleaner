import Capacity.SpatialVolumeGrowth
import Capacity.UniformBallVolume

/-! Early encounters with a distant obstacle. Separation removes the near mass in the
dyadic estimate. The all-radii thickened-volume bound is an explicit deterministic premise;
it is not asserted for the stopped cleaner history or added to its model. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

theorem spatialBallAverage_integral_le_of_separated_volume_growth {d t : ℕ} (hd : 4 ≤ d)
    (C : ℝ) (u : Space d) (F : Set (Space d)) {S h M : ℝ}
    (hh : 0 < h) (hS : S ≤ h) (hM : 0 ≤ M)
    (hsep : ∀ z ∈ F, 2 * h ≤ dist z u)
    (hmass : ∀ ρ : ℝ, h ≤ ρ → volume (F ∩ ball u ρ) ≤
      ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    (∫⁻ z in F, spatialBallAverage d t C u S z) ≤
      (ENNReal.ofReal C * volume (ball (0 : Space d) S) * ENNReal.ofReal M) *
        (2 * ENNReal.ofReal ((4 * h) ^ ((d : ℝ) / 2) *
          h ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))))) := by
  have hnear : F ∩ ball u (2 * h) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, hb⟩
    exact (not_lt_of_ge (hsep z hz)) (mem_ball.mp hb)
  have hbase := spatialBallAverage_integral_le_dyadic (t := t) (by omega) C u F hh hS
  rw [hnear, measure_empty, mul_zero, zero_add] at hbase
  exact hbase.trans (spatial_dyadic_tail_le_of_volume_growth hd C u F hh hM hmass)

def earlyGrowthCoefficient (d : ℕ) (h S : ℝ) : ℝ :=
  256 * S ^ d * ((4 * h) ^ ((d : ℝ) / 2) *
    h ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))))

theorem H1.transition_separated_growth_le {d : ℕ} (hd : 4 ≤ d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < T) (u : Space d)
    [IsProbabilityMeasure (law u)] (B : Set (Space d)) {s S h M : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hS : s + 3 * Real.sqrt d ≤ S)
    (hSh : S ≤ h) (hM : 0 ≤ M)
    (hsep : ∀ z ∈ cthickening (Real.sqrt d) B, 2 * h ≤ dist z u)
    (hmass : ∀ ρ : ℝ, h ≤ ρ → volume (cthickening (Real.sqrt d) B ∩ ball u ρ) ≤
      ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    transitionLaw law t u (cthickening s B) ≤
      ENNReal.ofReal C * ENNReal.ofReal M * ENNReal.ofReal (earlyGrowthCoefficient d h S) := by
  have hS0 : 0 ≤ S := (by positivity : 0 ≤ s + 3 * Real.sqrt d).trans hS
  have hvol : volume (ball (0 : Space d) (s + 3 * Real.sqrt d)) ≤
      ENNReal.ofReal (128 * S ^ d) :=
    (measure_mono (ball_subset_ball hS)).trans (volume_ball_le_uniform (by omega) _ hS0)
  have hprob := (hH1.transition_cthickening_le_spatial_integral (by omega) ht htT u B hs).trans
    (spatialBallAverage_integral_le_of_separated_volume_growth (t := t) hd C u
      (cthickening (Real.sqrt d) B) hh (hS.trans hSh) hM hsep hmass)
  apply hprob.trans
  calc
    _ ≤ (ENNReal.ofReal C * ENNReal.ofReal (128 * S ^ d) * ENNReal.ofReal M) *
        (2 * ENNReal.ofReal ((4 * h) ^ ((d : ℝ) / 2) *
          h ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))))) := by gcongr
    _ = _ := by
      unfold earlyGrowthCoefficient
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 256 * S ^ d),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 256)]
      norm_num
      ring

/-- A common averaging-radius bound gives a linear cost in the number of early times. -/
theorem H1.early_separated_growth_failure_le {d : ℕ} (hd : 4 ≤ d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    (u : Space d) [IsProbabilityMeasure (law u)] (B : Set (Space d))
    (s : ℕ → ℝ) {N : ℕ} (hT : (N : ℝ) < T) {S h M : ℝ}
    (hh : 0 < h) (hSh : S ≤ h) (hM : 0 ≤ M)
    (hs : ∀ n : ℕ, 1 ≤ n → n ≤ N → 0 ≤ s n)
    (hS : ∀ n : ℕ, 1 ≤ n → n ≤ N → s n + 3 * Real.sqrt d ≤ S)
    (hsep : ∀ z ∈ cthickening (Real.sqrt d) B, 2 * h ≤ dist z u)
    (hmass : ∀ ρ : ℝ, h ≤ ρ → volume (cthickening (Real.sqrt d) B ∩ ball u ρ) ≤
      ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    law u {w | ∃ i ∈ Finset.range N, w (i + 1) ∈ cthickening (s (i + 1)) B} ≤
      (N : ℝ≥0∞) * (ENNReal.ofReal C * ENNReal.ofReal M *
        ENNReal.ofReal (earlyGrowthCoefficient d h S)) := by
  classical
  let E (i : ℕ) := cthickening (s (i + 1)) B
  have heq : {w : Path d | ∃ i ∈ Finset.range N, w (i + 1) ∈ E i} =
      ⋃ i ∈ Finset.range N, (fun w : Path d => w (i + 1)) ⁻¹' E i := by ext w; simp
  change law u {w : Path d | ∃ i ∈ Finset.range N, w (i + 1) ∈ E i} ≤ _
  rw [heq]
  calc
    _ ≤ ∑ i ∈ Finset.range N, law u ((fun w : Path d => w (i + 1)) ⁻¹' E i) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal C * ENNReal.ofReal M *
        ENNReal.ofReal (earlyGrowthCoefficient d h S) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
      have htT : ((i + 1 : ℕ) : ℝ) < T :=
        (show ((i + 1 : ℕ) : ℝ) ≤ N by exact_mod_cast hiN).trans_lt hT
      rw [← transitionLaw_apply _ _ _ isClosed_cthickening.measurableSet]
      exact hH1.transition_separated_growth_le hd (by omega) htT u B
        (hs _ (by omega) hiN) hh (hS _ (by omega) hiN) hSh hM hsep hmass
    _ = _ := by simp

end Capacity
