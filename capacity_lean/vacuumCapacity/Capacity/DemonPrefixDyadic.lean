import Capacity.DemonPrefixBound
import Capacity.PrefixDyadic

/-! The Corollary 3.8 reduction for the actual prefix-preserving coupling.
`CleanerPrefixRetryControl` lists the remaining geometric and numerical inputs;
it is not part of the demon definition and no instance is assumed or asserted.
Every horizon uses the same saved-prefix coupling, even when retry parameters
and good-time events change with the comparison horizon. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace Capacity
namespace Demon

/-- Quantitative inputs for the already proved retry estimate at one horizon.
The probability bounds concern the actual saved-record search space. -/
structure CleanerPrefixRetryControl {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (D : Set (Space d))
    (start : Space d) (n T : ℕ) (ξ C c : ℝ) where
  windowLength : ℕ
  attempts : ℕ
  jumpBound : ℝ
  jump_nonneg : 0 ≤ jumpBound
  good : ℕ → Set (PairSample d Unit Unit Ω)
  adapted : ∀ t, MeasurableSet[noiseFiltration t] (good t)
  failure : ℝ≥0∞
  failure_le : ∀ t p, t ≤ T → p ∈ good t →
    pairFailureProbability μ config D (n + t) D (0 + t) T
      (noiseRun (pairSearchSample config (stay D Unit) n (stay D Unit) 0) p.1 p.2 t) ≤ failure
  windowError : ℝ≥0∞
  jumpError : ℝ≥0∞
  window_le : ((cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
    {p | ¬ HasGoodWindows good windowLength T p} ≤ windowError
  jump_le : ((cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
    {p | ¬ pairJumpBound config (stay D Unit) n (stay D Unit) 0 T jumpBound p} ≤ jumpError
  displacement_le : 2 * jumpBound * (attempts + 1) * (windowLength + 1) ≤
    ((n + T : ℕ) : ℝ) ^ (2 * ξ)
  error_le : failure ^ attempts + windowError + jumpError ≤
    ENNReal.ofReal (C * Real.exp (-c * Real.log ((n + T : ℕ) : ℝ) ^ 2))

end Demon

theorem UnitPoissonCountLaw.demon_prefix_retry_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) {start : Space d} {n T : ℕ} {ξ C c : ℝ}
    (a : Demon.CleanerPrefixRetryControl μ config D start n T ξ C c) :
    Demon.cleanerPrefixCoupling μ config D start n
      (prefixDiscrepancy n (n + T) (fun _ => ((n + T : ℕ) : ℝ) ^ (2 * ξ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.log ((n + T : ℕ) : ℝ) ^ 2)) := by
  apply (measure_mono (prefixDiscrepancy_mono_error (fun _ _ => a.displacement_le))).trans
  exact (hProcess.demon_cleanerPrefixCoupling_error_le hc hd hD start n T a.windowLength
    a.good a.adapted a.failure a.failure_le a.jumpBound a.jump_nonneg a.attempts).trans
    ((add_le_add (add_le_add le_rfl a.window_le) a.jump_le).trans a.error_le)

/-- A fixed split and all its comparison horizons give Corollary 3.8's profile
on the explicit coupling, without selecting a new measure for each horizon. -/
theorem UnitPoissonCountLaw.demon_prefix_time_profile_of_retry_controls
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) {start : Space d} {n T : ℕ}
    (hn : 1 ≤ n) {ξ C c : ℝ} (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hcpos : 0 < c)
    (hcontrol : ∀ s ≤ T, Nonempty (Demon.CleanerPrefixRetryControl μ config D start n s ξ C c)) :
    Demon.cleanerPrefixCoupling μ config D start n
      (prefixDiscrepancy n (n + T) (fun k => ((n : ℝ) + k) ^ (3 * ξ))) ≤
        ENNReal.ofReal (prefixTimeProfileConstant C c * Real.exp (-c * Real.log (n : ℝ) ^ 2)) := by
  let := (hProcess.demon_cleanerPrefixCoupling_law hc hd hD start n).probability
  apply prefixDiscrepancy_time_profile_le_of_pos _ hn hξ hC hcpos
  intro u hnu hu
  obtain ⟨a⟩ := hcontrol (u - n) (by omega)
  simpa only [Nat.add_sub_of_le hnu] using hProcess.demon_prefix_retry_bound hc hd hD a

/-- The same conclusion with the inclusive threshold printed in once.pdf. -/
theorem UnitPoissonCountLaw.demon_prefix_time_profile_ge_of_retry_controls
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) {start : Space d} {n T : ℕ}
    (hn : 1 ≤ n) {ξ C c : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C) (hcpos : 0 < c)
    (hcontrol : ∀ s ≤ T, Nonempty (Demon.CleanerPrefixRetryControl μ config D start n s ξ C c)) :
    Demon.cleanerPrefixCoupling μ config D start n
      {p : Path d × Path d | ∃ k ≤ n + T,
        ((n : ℝ) + k) ^ (3 * ξ) ≤ dist (p.1 k) (prefixJoin n p k)} ≤
        ENNReal.ofReal (prefixTimeProfileConstant C c * Real.exp (-c * Real.log (n : ℝ) ^ 2)) := by
  let := (hProcess.demon_cleanerPrefixCoupling_law hc hd hD start n).probability
  apply prefix_time_profile_ge_le _ hn hξ hC hcpos
  intro u hnu hu
  obtain ⟨a⟩ := hcontrol (u - n) (by omega)
  simpa only [Nat.add_sub_of_le hnu] using hProcess.demon_prefix_retry_bound hc hd hD a

/-- This supplies precisely the quantitative prefix interface consumed by the
capacity proofs, conditional on the displayed geometric retry controls. -/
theorem UnitPoissonCountLaw.demon_prefixConcatenationEstimate_of_retry_controls
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) {H : ℕ} {ξ C c : ℝ}
    (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hcpos : 0 < c)
    (hcontrol : ∀ start n T, 1 ≤ n → n + T ≤ H →
      Nonempty (Demon.CleanerPrefixRetryControl μ config D start n T ξ C c)) :
    PrefixConcatenationEstimate (poissonGreedyLaw μ config) H ξ (prefixTimeProfileConstant C c) c := by
  apply prefixConcatenationEstimate_of_fixed_couplings hξ hC hcpos
    (Demon.cleanerPrefixCoupling μ config D)
    (fun start n => hProcess.demon_cleanerPrefixCoupling_law hc hd hD start n)
  intro start n u hn hnu hu
  obtain ⟨a⟩ := hcontrol start n (u - n) hn (by omega)
  simpa only [Nat.add_sub_of_le hnu] using hProcess.demon_prefix_retry_bound hc hd hD a

end Capacity
