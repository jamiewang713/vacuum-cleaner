import Capacity.DemonConcentrationError
import Capacity.DemonPrefixFreshVolume

/-! The improved short-time history estimate and the all-finite-horizon
fresh-volume jump bound on the same prefix-preserving coupling. The geometric
inputs remain explicit; no density of good times is built into the model. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.demon_prefix_error_le_concentration
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 8 ≤ d)
    {T₀ C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T₀ C)
    (start : Space d) (n T L K : ℕ) {N : ℕ} {ρ η M J : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hNT : N ≤ T) (hT : (T : ℝ) < T₀)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M) (hJ : 0 ≤ J) (a : ℝ)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (G : ℕ → Set (Demon.PairSample d Unit Unit Ω))
    (hG : ∀ t, MeasurableSet[noiseFiltration t] (G t))
    (hgeometry : ∀ t p, t ≤ T → p ∈ G t →
      let o := noiseRun
        (Demon.pairSearchSample config (Demon.stay univ Unit) n (Demon.stay univ Unit) 0) p.1 p.2 t
      Demon.ConcentrationHistoryGeometry o.1.2 (n + t) N ρ M v V ∧
        Demon.ConcentrationHistoryGeometry o.2.2 (0 + t) N ρ M v V) :
    Demon.cleanerPrefixCoupling μ config univ start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (K + 1) * (L + 1))) ≤
      (2 * Demon.concentrationHistoryError d N ρ η C M v V) ^ K +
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
  have h := hProcess.demon_pair_failure_univ_le_concentration hd hH1 o (n + t) (0 + t)
    (H := T - N) hN (by simpa only [htotal] using hT) hρ hη hM hscale hg.1 hg.2
  simpa only [htotal] using h

end Capacity
