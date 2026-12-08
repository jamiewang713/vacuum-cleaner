import Capacity.Definitions
import Capacity.TranslationMass
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

/-! Translated path laws and a spatial H1 input.
Translation is used here as a construction of a family from an origin law. PoissonTranslation
proves that this family is the actual Poisson cleaner's law. This spatial
estimate is stronger than the radial H1 currently stated in main.tex; the
latter is recorded separately as RadialH1 in RadialHistoryKernel. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Capacity

open Parameters

def translatedFreshLaw {d : ℕ} (μ : Measure (Path d)) : FreshLaw d :=
  fun u => μ.map (fun v n => u + v n)

def transitionLaw {d : ℕ} (law : FreshLaw d) (t : ℕ) (u : Space d) : Measure (Space d) :=
  (law u).map (fun v => v t)

def timeDecay (d t : ℕ) : ℝ := (t : ℝ) ^ (-((d : ℝ) / 2 - 1 / (100 * (d : ℝ))))

/-- Spatial H1 used by the existing kernel estimates. Extended powers keep
the infinite value at zero distance. This is not the manuscript's radial H1. -/
def H1 {d : ℕ} (law : FreshLaw d) (T C : ℝ) : Prop :=
  ∀ (t : ℕ), 1 ≤ t → (t : ℝ) < T → ∀ u v : Space d,
    law u ((fun w => w t) ⁻¹' Metric.ball v (Real.sqrt d)) ≤
      ENNReal.ofReal C * min (ENNReal.ofReal (timeDecay d t))
        ((ENNReal.ofReal (dist v u)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))))

theorem transitionLaw_apply {d : ℕ} (law : FreshLaw d) (t : ℕ) (u : Space d)
    {E : Set (Space d)} (hE : MeasurableSet E) :
    transitionLaw law t u E = law u ((fun w => w t) ⁻¹' E) := by
  exact Measure.map_apply (measurable_pi_apply t) hE

theorem H1.transition_ball_le {d : ℕ} {law : FreshLaw d} {T C : ℝ}
    (h : H1 law T C) {t : ℕ} (ht : 1 ≤ t) (hT : (t : ℝ) < T) (u v : Space d) :
    transitionLaw law t u (Metric.ball v (Real.sqrt d)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t) := by
  rw [transitionLaw_apply _ _ _ measurableSet_ball]
  exact (h t ht hT u v).trans (mul_le_mul_right (min_le_left _ _) _)

theorem translated_transition_apply {d : ℕ} (μ : Measure (Path d))
    (t : ℕ) (u : Space d) {E : Set (Space d)} (hE : MeasurableSet E) :
    transitionLaw (translatedFreshLaw μ) t u E =
      (μ.map (fun w => w t)) ((fun z => u + z) ⁻¹' E) := by
  rw [transitionLaw_apply _ _ _ hE]
  rw [translatedFreshLaw, Measure.map_apply (by fun_prop)
    (hE.preimage (measurable_pi_apply t)),
    Measure.map_apply (measurable_pi_apply t) (hE.preimage (by fun_prop))]
  rfl

theorem translated_path_transition_mass {d : ℕ} (μ : Measure (Path d))
    [IsProbabilityMeasure μ] (t : ℕ) {E : Set (Space d)} (hE : MeasurableSet E) :
    (∫⁻ u : Space d, transitionLaw (translatedFreshLaw μ) t u E) = volume E := by
  simp_rw [translated_transition_apply μ t _ hE]
  let : IsProbabilityMeasure (μ.map (fun w => w t)) :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply t).aemeasurable
  exact translated_transition_mass _ hE

theorem restricted_path_transition_mass_le {d : ℕ} (μ : Measure (Path d))
    [IsProbabilityMeasure μ] (t : ℕ) {E : Set (Space d)} (hE : MeasurableSet E)
    (A : Set (Space d)) :
    (∫⁻ u in A, transitionLaw (translatedFreshLaw μ) t u E) ≤ volume E := by
  calc
    _ ≤ ∫⁻ u : Space d, transitionLaw (translatedFreshLaw μ) t u E :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := translated_path_transition_mass μ t hE

end Capacity
