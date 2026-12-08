import Capacity.HeavinessDiagnostic

/-! Consequences of the retained thickened-heaviness definition.
These results distinguish its useful fresh-volume consequence from the obstruction to
using the inherited threshold at small radii. No H2 estimate is assumed or changed here. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem thickened_inter_ball_eq_of_small_radius {d : ℕ} {A : Set (Space d)}
    {z : Space d} (hz : z ∈ closure A) {ρ : ℝ} (hρ : ρ ≤ Real.sqrt d) :
    cthickening (Real.sqrt d) A ∩ ball z ρ = ball z ρ := by
  apply inter_eq_right.mpr
  intro w hw
  have hmem := mem_cthickening_of_dist_le w z (Real.sqrt d) (closure A) hz
    ((mem_ball.mp hw).le.trans hρ)
  simpa only [cthickening_closure] using hmem

/-- At radii at most sqrt(d), non-heaviness at a swept-set point requires a threshold
strictly greater than the entire ball volume. -/
theorem not_heavy_small_radius_iff {d : ℕ} {A : Set (Space d)}
    {z : Space d} (hz : z ∈ closure A) {ρ : ℝ} (hρ : ρ ≤ Real.sqrt d)
    (h : ℝ → ℝ≥0∞) :
    ¬ HeavyIn h A z ρ ↔ volume (ball z ρ) < h ρ := by
  unfold HeavyIn
  rw [thickened_inter_ball_eq_of_small_radius hz hρ]
  exact not_le

theorem unthickened_volume_lt_of_not_heavy {d : ℕ} {A : Set (Space d)}
    {z : Space d} {ρ : ℝ} {h : ℝ → ℝ≥0∞} (hn : ¬ HeavyIn h A z ρ) :
    volume (A ∩ ball z ρ) < h ρ := by
  have hsub : A ∩ ball z ρ ⊆ cthickening (Real.sqrt d) A ∩ ball z ρ := by
    intro w hw
    exact ⟨self_subset_cthickening A hw.1, hw.2⟩
  exact (measure_mono hsub).trans_lt (lt_of_not_ge hn)

/-- Thickened non-heaviness supplies the fresh volume needed for a Poisson no-overshoot
argument whenever the numerical threshold is at most half the ball volume.
The threshold comparison must be proved at the radius where this result is used. -/
theorem thickened_fresh_volume_half_le_of_not_heavy {d : ℕ} {A : Set (Space d)}
    {z : Space d} {ρ : ℝ} {h : ℝ → ℝ≥0∞} (hn : ¬ HeavyIn h A z ρ)
    (hh : h ρ ≤ volume (ball z ρ) / 2) :
    volume (ball z ρ) / 2 ≤ volume (ball z ρ \ cthickening (Real.sqrt d) A) := by
  have hfin : volume (ball z ρ ∩ cthickening (Real.sqrt d) A) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  have hdiff : volume (ball z ρ \ cthickening (Real.sqrt d) A) =
      volume (ball z ρ) - volume (ball z ρ ∩ cthickening (Real.sqrt d) A) := by
    exact ENNReal.eq_sub_of_add_eq hfin
      (measure_sdiff_add_inter _ isClosed_cthickening.measurableSet)
  have hhalf : volume (ball z ρ ∩ cthickening (Real.sqrt d) A) ≤ volume (ball z ρ) / 2 := by
    rw [inter_comm]
    exact (lt_of_not_ge hn).le.trans hh
  calc
    _ = volume (ball z ρ) - volume (ball z ρ) / 2 :=
      (ENNReal.sub_half measure_ball_lt_top.ne).symm
    _ ≤ volume (ball z ρ) - volume (ball z ρ ∩ cthickening (Real.sqrt d) A) :=
      tsub_le_tsub_left hhalf _
    _ = volume (ball z ρ \ cthickening (Real.sqrt d) A) := hdiff.symm

theorem fresh_volume_half_le_of_not_heavy {d : ℕ} {A : Set (Space d)}
    {z : Space d} {ρ : ℝ} {h : ℝ → ℝ≥0∞} (hn : ¬ HeavyIn h A z ρ)
    (hh : h ρ ≤ volume (ball z ρ) / 2) :
    volume (ball z ρ) / 2 ≤ volume (ball z ρ \ A) := by
  refine (thickened_fresh_volume_half_le_of_not_heavy hn hh).trans ?_
  apply measure_mono
  intro w hw
  exact ⟨hw.1, fun hwA => hw.2 (self_subset_cthickening A hwA)⟩

end Capacity
