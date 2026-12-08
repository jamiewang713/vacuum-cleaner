import Capacity.Definitions
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic

/-!
# Conservation of Lebesgue mass for translated transition laws

For any displacement distribution, translating it by the starting point preserves total
Lebesgue mass. This proves the measure-theoretic identity used in the first half of Lemma 11.
PoissonTranslation identifies the actual cleaner's law with this translated family from
the original Poisson count specification; no translation-invariance premise is added.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Capacity

theorem translated_transition_mass {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {E : Set (Space d)} (hE : MeasurableSet E) :
    (∫⁻ u : Space d, μ ((fun z => u + z) ⁻¹' E)) = volume E := by
  have hsection (u : Space d) :
      μ ((fun z => u + z) ⁻¹' E) = ∫⁻ z, E.indicator (1 : Space d → ℝ≥0∞) (u + z) ∂μ := by
    rw [← lintegral_indicator_one (hE.preimage (by fun_prop))]
    congr 1
  simp_rw [hsection]
  rw [lintegral_lintegral_swap]
  · have hinner (z : Space d) :
        (∫⁻ u : Space d, E.indicator (1 : Space d → ℝ≥0∞) (u + z)) = volume E := by
      have hpre : MeasurableSet ((fun u : Space d => u + z) ⁻¹' E) :=
        hE.preimage (by fun_prop)
      have hind : (fun u : Space d => E.indicator (1 : Space d → ℝ≥0∞) (u + z)) =
          ((fun u : Space d => u + z) ⁻¹' E).indicator 1 := by
        rfl
      rw [hind, lintegral_indicator_one hpre]
      exact measure_preimage_add_right volume z E
    simp_rw [hinner]
    simp
  · exact ((measurable_const.indicator hE).comp (by fun_prop)).aemeasurable

theorem restricted_translated_transition_mass_le {d : ℕ}
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {E : Set (Space d)} (hE : MeasurableSet E) (A : Set (Space d)) :
    (∫⁻ u in A, μ ((fun z => u + z) ⁻¹' E)) ≤ volume E := by
  calc
    _ ≤ ∫⁻ u : Space d, μ ((fun z => u + z) ⁻¹' E) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := translated_transition_mass μ hE

end Capacity
