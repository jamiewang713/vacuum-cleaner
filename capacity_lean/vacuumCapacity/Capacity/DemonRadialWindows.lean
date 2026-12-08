import Capacity.DemonGeometricMeasurability
import Capacity.DemonRadialPrefix

/-! Concrete adapted restart windows for the manuscript's radial H1.
The all-real-radius condition is measurable by the exact rational-radius
criterion. The restart policy continues to see the complete swept record. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

theorem measurableSet_radialHistoryGeometry {d : ℕ} (n N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) :
    MeasurableSet {r : Record d | RadialHistoryGeometry r n N ρ M v V} := by
  have heq : {r : Record d | RadialHistoryGeometry r n N ρ M v V} =
      {r | volume (Metric.ball (r.2 n) ρ ∩ closure (history r n)) ≤ v} ∩
      ({r | volume (Metric.ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (history r n)) ≤ V} ∩
      {r | ∀ s : ℝ, (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ s →
        volume (Metric.cthickening (Real.sqrt d) (history r n) ∩ Metric.ball (r.2 n) s) ≤
          ENNReal.ofReal (M * s ^ ((d : ℝ) / 2))}) := by
    ext r
    exact ⟨fun h => ⟨h.first_volume, h.larger_volume, h.growth⟩,
      fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [heq]
  exact (measurableSet_le (measurable_local_closed_history_volume n ρ) measurable_const).inter
    ((measurableSet_le (measurable_local_closed_history_volume n ((N : ℝ) * ρ)) measurable_const).inter
      (measurableSet_history_growth n (Real.sqrt d) ((N : ℝ) ^ (1 / 4 : ℝ) / 2)
        M ((d : ℝ) / 2) (by positivity)))

theorem radialHistoryGeometry_observed_iff {d : ℕ} (r : Record d) (n N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) :
    RadialHistoryGeometry (observed n r) n N ρ M v V ↔
      RadialHistoryGeometry r n N ρ M v V := by
  have hx := observed_endpoint n r
  have hh := history_observed n r
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩
  · simpa only [hx, hh] using h.first_volume
  · simpa only [hx, hh] using h.larger_volume
  · simpa only [hx, hh] using h.growth
  · simpa only [hx, hh] using h.first_volume
  · simpa only [hx, hh] using h.larger_volume
  · simpa only [hx, hh] using h.growth

theorem radialHistoryGeometry_measurable_past
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (config : Ω → Configuration d) {D : Set (Space d)} (π : Policy d D E)
    (start : Space d) (n N : ℕ) (ρ M : ℝ) (v V : ℝ≥0∞) :
    MeasurableSet[processInformation config π start n]
      {p : E × Ω | RadialHistoryGeometry (observation config π start n p).2 n N ρ M v V} :=
  (measurableSet_radialHistoryGeometry n N ρ M v V).preimage
    (measurable_snd.comp (comap_measurable (observation config π start n)))

variable {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace E₁] [MeasurableSpace E₂] {D₁ D₂ : Set (Space d)}

def pairRadialGood (config : Ω → Configuration d)
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) (t : ℕ) : Set (PairSample d E₁ E₂ Ω) :=
  {p | let o := noiseRun (pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t
    RadialHistoryGeometry o.1.2 (n₁ + t) N ρ M v V ∧
      RadialHistoryGeometry o.2.2 (n₂ + t) N ρ M v V}

theorem pairRadialGood_measurable_past
    {config : Ω → Configuration d} (hc : Measurable config)
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) (default : Ω) (t : ℕ) :
    MeasurableSet[noiseFiltration t] (pairRadialGood config π₁ n₁ π₂ n₂ N ρ M v V t) := by
  have hR := noiseRun_measurable_past (pairSearchSample config π₁ n₁ π₂ n₂)
    (measurable_pairSearchSample hc π₁ hD₁ n₁ π₂ hD₂ n₂) default t
  exact ((measurableSet_radialHistoryGeometry (n₁ + t) N ρ M v V).preimage
    (measurable_snd.comp (measurable_fst.comp hR))).inter
    ((measurableSet_radialHistoryGeometry (n₂ + t) N ρ M v V).preimage
      (measurable_snd.comp (measurable_snd.comp hR)))

theorem radialCouplingAttemptTime_isStoppingTime
    {config : Ω → Configuration d} (hc : Measurable config)
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) (default : Ω)
    (start : PairSample d E₁ E₂ Ω → ℕ∞) (hstart : IsStoppingTime noiseFiltration start) (i : ℕ) :
    IsStoppingTime noiseFiltration
      (pairCouplingAttemptTime config π₁ n₁ π₂ n₂
        (pairRadialGood config π₁ n₁ π₂ n₂ N ρ M v V) start i) :=
  pairCouplingAttemptTime_isStoppingTime hc π₁ hD₁ n₁ π₂ hD₂ n₂ default _
    (pairRadialGood_measurable_past hc π₁ hD₁ n₁ π₂ hD₂ n₂ N ρ M v V default) start hstart i

end Demon

theorem UnitPoissonCountLaw.demon_prefix_error_le_radial_windows
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {T₀ : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T₀)
    (start : Space d) (n T L K : ℕ) {N : ℕ} {ρ η M J : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hNT : N ≤ T) (hT : (T : ℝ) ≤ T₀)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M) (hJ : 0 ≤ J) (a : ℝ)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    Demon.cleanerPrefixCoupling μ config univ start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (K + 1) * (L + 1))) ≤
      (2 * Demon.radialConcentrationError d N ρ η M v V) ^ K +
        ((Demon.cleanerSavedPairLaw μ config univ start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
          {p | ¬ HasGoodWindows
            (Demon.pairRadialGood config (Demon.stay univ Unit) n (Demon.stay univ Unit) 0
              N ρ M v V) L T p} +
        (poissonGreedyLaw μ config start (freshVolumeDeficit n T J a) +
          poissonGreedyLaw μ config 0 (freshVolumeDeficit 0 T J a) +
          2 * (T : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a))) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  apply hProcess.demon_prefix_error_le_radial_concentration hc hd hH1 start n T L K
    hN hNT hT hρ hη hM hJ a hscale _
    (Demon.pairRadialGood_measurable_past hc (Demon.stay univ Unit) MeasurableSet.univ n
      (Demon.stay univ Unit) MeasurableSet.univ 0 N ρ M v V (Classical.ofNonempty : Ω))
  intro t p _ hp
  exact hp

end Capacity
