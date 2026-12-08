import Capacity.DemonRadialConcentration
import Capacity.DemonPrefixFreshVolume

/-! The once-style two-block prefix coupling with radial H1. The coupled
law is the existing prefix-preserving law with an independent fresh suffix;
good-window and fresh-volume failure probabilities remain explicit. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.demon_prefix_error_le_radial_concentration
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {T₀ : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T₀)
    (start : Space d) (n T L K : ℕ) {N : ℕ} {ρ η M J : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hNT : N ≤ T) (hT : (T : ℝ) ≤ T₀)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M) (hJ : 0 ≤ J) (a : ℝ)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (G : ℕ → Set (Demon.PairSample d Unit Unit Ω))
    (hG : ∀ t, MeasurableSet[noiseFiltration t] (G t))
    (hgeometry : ∀ t p, t ≤ T → p ∈ G t →
      let o := noiseRun
        (Demon.pairSearchSample config (Demon.stay univ Unit) n (Demon.stay univ Unit) 0) p.1 p.2 t
      Demon.RadialHistoryGeometry o.1.2 (n + t) N ρ M v V ∧
        Demon.RadialHistoryGeometry o.2.2 (0 + t) N ρ M v V) :
    Demon.cleanerPrefixCoupling μ config univ start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (K + 1) * (L + 1))) ≤
      (2 * Demon.radialConcentrationError d N ρ η M v V) ^ K +
        ((Demon.cleanerSavedPairLaw μ config univ start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
          {p | ¬ HasGoodWindows G L T p} +
        (poissonGreedyLaw μ config start (freshVolumeDeficit n T J a) +
          poissonGreedyLaw μ config 0 (freshVolumeDeficit 0 T J a) +
          2 * (T : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a))) := by
  apply hProcess.demon_prefix_error_le_fresh_volume hc (by omega) MeasurableSet.univ
    start n T L G hG _ _ J hJ K a
  intro t p ht hp
  let o := noiseRun
    (Demon.pairSearchSample config (Demon.stay univ Unit) n (Demon.stay univ Unit) 0) p.1 p.2 t
  have hg := hgeometry t p ht hp
  have htotal : N + (T - N) = T := Nat.add_sub_of_le hNT
  have h := hProcess.demon_pair_failure_univ_le_radial_concentration hd hH1 o (n + t) (0 + t)
    (H := T - N) hN (by simpa only [htotal] using hT) hρ hη hM hscale hg.1 hg.2
  simpa only [htotal] using h

end Capacity
