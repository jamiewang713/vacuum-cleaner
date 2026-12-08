import Capacity.DemonGeometricMeasurability
import Capacity.DemonConcentrationPrefix

/-! Concrete opportunities and stopping rules for the geometric coupling.
The good event tests both full retained histories. Its adaptation is proved,
not assumed. Frequency of these events remains a quantitative obligation. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

variable {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace E₁] [MeasurableSpace E₂]
  {D₁ D₂ : Set (Space d)}

def pairConcentrationGood (config : Ω → Configuration d)
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) (t : ℕ) : Set (PairSample d E₁ E₂ Ω) :=
  {p | let o := noiseRun (pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t
    ConcentrationHistoryGeometry o.1.2 (n₁ + t) N ρ M v V ∧
      ConcentrationHistoryGeometry o.2.2 (n₂ + t) N ρ M v V}

theorem pairConcentrationGood_measurable_past
    {config : Ω → Configuration d} (hc : Measurable config)
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) (default : Ω) (t : ℕ) :
    MeasurableSet[noiseFiltration t] (pairConcentrationGood config π₁ n₁ π₂ n₂ N ρ M v V t) := by
  have hR := noiseRun_measurable_past (pairSearchSample config π₁ n₁ π₂ n₂)
    (measurable_pairSearchSample hc π₁ hD₁ n₁ π₂ hD₂ n₂) default t
  exact ((measurableSet_concentrationHistoryGeometry (n₁ + t) N ρ M v V).preimage
    (measurable_snd.comp (measurable_fst.comp hR))).inter
    ((measurableSet_concentrationHistoryGeometry (n₂ + t) N ρ M v V).preimage
      (measurable_snd.comp (measurable_snd.comp hR)))

theorem geometricCouplingAttemptTime_isStoppingTime
    {config : Ω → Configuration d} (hc : Measurable config)
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) (default : Ω)
    (start : PairSample d E₁ E₂ Ω → ℕ∞) (hstart : IsStoppingTime noiseFiltration start) (i : ℕ) :
    IsStoppingTime noiseFiltration
      (pairCouplingAttemptTime config π₁ n₁ π₂ n₂
        (pairConcentrationGood config π₁ n₁ π₂ n₂ N ρ M v V) start i) :=
  pairCouplingAttemptTime_isStoppingTime hc π₁ hD₁ n₁ π₂ hD₂ n₂ default _
    (pairConcentrationGood_measurable_past hc π₁ hD₁ n₁ π₂ hD₂ n₂ N ρ M v V default)
    start hstart i

end Demon

/-- No user-supplied good event or measurability premise is needed: the
window event is the explicit condition on the two actual retained histories. -/
theorem UnitPoissonCountLaw.demon_prefix_error_le_geometric_windows
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 8 ≤ d)
    {T₀ C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T₀ C)
    (start : Space d) (n T L K : ℕ) {N : ℕ} {ρ η M J : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hNT : N ≤ T) (hT : (T : ℝ) < T₀)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M) (hJ : 0 ≤ J) (a : ℝ)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ))))) :
    Demon.cleanerPrefixCoupling μ config univ start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (K + 1) * (L + 1))) ≤
      (2 * Demon.concentrationHistoryError d N ρ η C M v V) ^ K +
        ((Demon.cleanerSavedPairLaw μ config univ start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
          {p | ¬ HasGoodWindows
            (Demon.pairConcentrationGood config (Demon.stay univ Unit) n (Demon.stay univ Unit) 0
              N ρ M v V) L T p} +
        (poissonGreedyLaw μ config start (freshVolumeDeficit n T J a) +
          poissonGreedyLaw μ config 0 (freshVolumeDeficit 0 T J a) +
          2 * (T : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a))) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  apply hProcess.demon_prefix_error_le_concentration hc hd hH1 start n T L K
    hN hNT hT hρ hη hM hJ a hscale _
    (Demon.pairConcentrationGood_measurable_past hc (Demon.stay univ Unit) MeasurableSet.univ n
      (Demon.stay univ Unit) MeasurableSet.univ 0 N ρ M v V (Classical.ofNonempty : Ω))
  intro t p _ hp
  exact hp

end Capacity
