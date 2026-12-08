import Capacity.CellGeometry
import Capacity.TransitionLaw

/-! A consistency check on combining the revised thickened-set heaviness with the
large-radius threshold in main.tex. It does not modify the definition or the threshold. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem volume_ball_center_eq {d : ℕ} (z : Space d) (ρ : ℝ) :
    volume (ball z ρ) = volume (ball (0 : Space d) ρ) := by
  calc
    _ = volume ((fun w : Space d => w + z) ⁻¹' ball z ρ) :=
      (measure_preimage_add_right volume z _).symm
    _ = _ := by
      congr 1
      ext w
      simp [mem_ball, dist_eq_norm]

theorem one_le_volume_sqrt_dim_ball {d : ℕ} (hd : 0 < d) (z : Space d) :
    (1 : ℝ≥0∞) ≤ volume (ball z (Real.sqrt d)) := by
  have hsub : closedCube z 1 ⊆ ball z (Real.sqrt d) := by
    intro w hw
    exact dist_lt_sqrt_dim_of_coordinates hd hw
  have h := measure_mono hsub (μ := volume)
  rw [closedCube_volume z (by norm_num), one_pow, ENNReal.ofReal_one] at h
  exact h

/-- Any nonempty set is already heavy at radius sqrt(d) if the threshold there is
the square root of ball volume. This is incompatible with calling such a set locally
non-heavy at every radius between c*sqrt(d) and r when sqrt(d) is in that range. -/
theorem heavy_at_sqrt_dim_of_mem {d : ℕ} (hd : 0 < d)
    {h : ℝ → ℝ≥0∞} (hthreshold : h (Real.sqrt d) ≤
      (volume (ball (0 : Space d) (Real.sqrt d))) ^ (1 / 2 : ℝ))
    {A : Set (Space d)} {z : Space d} (hz : z ∈ A) :
    HeavyIn h A z (Real.sqrt d) := by
  have hball : ball z (Real.sqrt d) ⊆ cthickening (Real.sqrt d) A := by
    intro w hw
    exact mem_cthickening_of_dist_le w z _ A hz (mem_ball.mp hw).le
  have hvol := one_le_volume_sqrt_dim_ball hd z
  have hpower := ENNReal.rpow_le_rpow_of_exponent_le hvol
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  rw [ENNReal.rpow_one] at hpower
  unfold HeavyIn
  rw [inter_eq_right.mpr hball]
  rw [← volume_ball_center_eq z (Real.sqrt d)] at hthreshold
  exact hthreshold.trans hpower

theorem heavy_at_sqrt_dim_of_mem_closure {d : ℕ} (hd : 0 < d)
    {h : ℝ → ℝ≥0∞} (hthreshold : h (Real.sqrt d) ≤
      (volume (ball (0 : Space d) (Real.sqrt d))) ^ (1 / 2 : ℝ))
    {A : Set (Space d)} {z : Space d} (hz : z ∈ closure A) :
    HeavyIn h A z (Real.sqrt d) := by
  have hheavy := heavy_at_sqrt_dim_of_mem hd hthreshold hz
  simpa only [HeavyIn, cthickening_closure] using hheavy

theorem empty_of_nonheavy_at_sqrt_dim {d : ℕ} (hd : 0 < d)
    {h : ℝ → ℝ≥0∞} (hthreshold : h (Real.sqrt d) ≤
      (volume (ball (0 : Space d) (Real.sqrt d))) ^ (1 / 2 : ℝ))
    {A : Set (Space d)} (hA : ∀ z ∈ A, ¬ HeavyIn h A z (Real.sqrt d)) :
    A = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact hA z hz (heavy_at_sqrt_dim_of_mem hd hthreshold hz)

end Capacity
