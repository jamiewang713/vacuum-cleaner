import Capacity.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Finiteness of the actual closed grid cells used in the capacity definition. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Capacity.Parameters

variable {d : ℕ} (p : Parameters d)

theorem local_cells_finite (hδ : 0 < p.delta) :
    {k : GridIndex d | (p.cell k ∩ Metric.ball p.x (2 * p.r)).Nonempty}.Finite := by
  let M : ℝ := (2 * p.r + ‖p.x‖ + p.delta / 2) / p.delta
  have hfinite : {k : GridIndex d | ∀ i, k i ∈ Set.Icc ⌈-M⌉ ⌊M⌋}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  apply hfinite.subset
  intro k hk i
  obtain ⟨z, hzcell, hzball⟩ := hk
  have hzdist : dist z p.x < 2 * p.r := hzball
  have hzcoord : |z i| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hznorm : ‖z‖ ≤ dist z p.x + ‖p.x‖ := by
    calc
      ‖z‖ = ‖(z - p.x) + p.x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - p.x‖ + ‖p.x‖ := norm_add_le _ _
      _ = _ := by rw [dist_eq_norm]
  have hcell : |z i - p.delta * (k i : ℝ)| ≤ p.delta / 2 := hzcell i
  have hcenter : |p.delta * (k i : ℝ)| ≤ |z i| + |z i - p.delta * (k i : ℝ)| := by
    calc
      _ = |(p.delta * (k i : ℝ) - z i) + z i| := by rw [sub_add_cancel]
      _ ≤ |p.delta * (k i : ℝ) - z i| + |z i| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm]; ring
  have hcoord : |(k i : ℝ)| ≤ M := by
    apply (le_div_iff₀ hδ).2
    rw [abs_mul, abs_of_pos hδ] at hcenter
    nlinarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hcoord
  exact ⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩

theorem annular_cells_finite (hδ : 0 < p.delta) (A : Set (Space d)) :
    {k : GridIndex d | p.annularUsable A k}.Finite :=
  (p.local_cells_finite hδ).subset (fun _ hk => hk.2)

theorem annularCapacity_eq_finite_sum (hδ : 0 < p.delta) (law : FreshLaw d)
    (A : Set (Space d)) :
    p.annularCapacity law A = ENNReal.ofReal (p.delta ^ d) *
      ∑ k ∈ (p.annular_cells_finite hδ A).toFinset, p.escapeWeight law A k := by
  classical
  unfold annularCapacity
  congr 1
  rw [tsum_eq_sum (s := (p.annular_cells_finite hδ A).toFinset)]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [if_pos (by simpa using hk)]
  · intro k hk
    rw [if_neg (by simpa using hk)]

theorem annularCapacity_lt_top (hδ : 0 < p.delta) (law : FreshLaw d)
    (hlaw : ∀ z, IsProbabilityMeasure (law z)) (A : Set (Space d)) :
    p.annularCapacity law A < ∞ := by
  rw [p.annularCapacity_eq_finite_sum hδ law A]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply ENNReal.sum_lt_top.mpr
  intro k _
  exact lt_of_le_of_lt (p.escapeWeight_le_one law hlaw A k) (by simp)

theorem usableLevel_finite (hδ : 0 < p.delta) (law : FreshLaw d)
    (A : Set (Space d)) (q : ℝ≥0∞) : (p.usableLevel law A q).Finite :=
  (p.annular_cells_finite hδ A).subset (fun _ hk => hk.1)

theorem annularCapacity_toReal (hδ : 0 < p.delta) (law : FreshLaw d)
    (hlaw : ∀ z, IsProbabilityMeasure (law z)) (A : Set (Space d)) :
    (p.annularCapacity law A).toReal = p.delta ^ d *
      ∑ k ∈ (p.annular_cells_finite hδ A).toFinset, (p.escapeWeight law A k).toReal := by
  rw [p.annularCapacity_eq_finite_sum hδ law A, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hδ.le _)]
  congr 1
  apply ENNReal.toReal_sum
  intro k _
  exact ne_top_of_le_ne_top (by simp) (p.escapeWeight_le_one law hlaw A k)

end Capacity.Parameters
