import Capacity.DemonOccupancyPrefix
import Capacity.DemonRadialDensity

/-! Radial-H1 concatenation with an unconditional long-horizon jump cost.
The only remaining event probabilities concern actual radial good-time density;
no fresh-volume event or Brownian/concatenation assumption is used for jumps. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.demon_prefix_error_le_radial_occupancy_windows
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {T₀ : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T₀)
    (start : Space d) (n T L K : ℕ) {N : ℕ} {ρ η M J : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hNT : N ≤ T) (hT : (T : ℝ) ≤ T₀)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M) (hJ : 0 < J)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    Demon.cleanerPrefixCoupling μ config univ start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (K + 1) * (L + 1))) ≤
      (2 * Demon.radialConcentrationError d N ρ η M v V) ^ K +
        ((Demon.cleanerSavedPairLaw μ config univ start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
          {p | ¬ HasGoodWindows
            (Demon.pairRadialGood config (Demon.stay univ Unit) n (Demon.stay univ Unit) 0
              N ρ M v V) L T p} +
        (2 * occupancyJumpError d (n + T) J) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  apply hProcess.demon_prefix_error_le_occupancy_jumps hc (by omega) MeasurableSet.univ
    start n T L _ (Demon.pairRadialGood_measurable_past hc
      (Demon.stay univ Unit) MeasurableSet.univ n (Demon.stay univ Unit) MeasurableSet.univ
      0 N ρ M v V (Classical.ofNonempty : Ω)) _ _ hJ K
  intro t p _ht hp
  let o := noiseRun
    (Demon.pairSearchSample config (Demon.stay univ Unit) n (Demon.stay univ Unit) 0) p.1 p.2 t
  have hg : Demon.RadialHistoryGeometry o.1.2 (n + t) N ρ M v V ∧
      Demon.RadialHistoryGeometry o.2.2 (0 + t) N ρ M v V := hp
  have htotal : N + (T - N) = T := Nat.add_sub_of_le hNT
  have h := hProcess.demon_pair_failure_univ_le_radial_concentration hd hH1 o (n + t) (0 + t)
    (H := T - N) hN (by simpa only [htotal] using hT) hρ hη hM hscale hg.1 hg.2
  simpa only [htotal] using h

theorem UnitPoissonCountLaw.demon_prefix_error_le_radial_occupancy_density
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {T₀ : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T₀)
    (start : Space d) (n T L K : ℕ) {N : ℕ} {ρ η M J : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hNT : N ≤ T) (hT : (T : ℝ) ≤ T₀)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M) (hJ : 0 < J)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    Demon.cleanerPrefixCoupling μ config univ start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (K + 1) * (L + 1))) ≤
      (2 * Demon.radialConcentrationError d N ρ η M v V) ^ K +
        (((Measure.dirac ()).prod μ)
          {p | (Demon.observation config (Demon.stay univ Unit) start (n + (T + L)) p).2 ∈
            Demon.radialGeometryDensityFailure n N L T ρ M v V} +
          ((Measure.dirac ()).prod μ)
          {p | (Demon.observation config (Demon.stay univ Unit) 0 (T + L) p).2 ∈
            Demon.radialGeometryDensityFailure 0 N L T ρ M v V}) +
        (2 * occupancyJumpError d (n + T) J) := by
  let σ := Demon.cleanerSavedPairLaw μ config univ start n
  have : IsProbabilityMeasure σ :=
    Demon.cleanerSavedPairLaw_probability μ hc MeasurableSet.univ start n
  have hσ₂ : σ.map Prod.snd = ((Measure.dirac ()).prod μ).map
      (Demon.observation config (Demon.stay univ Unit) 0 0) := by
    calc
      _ = σ.map (fun _ => Demon.initialObservation () (0 : Space d)) :=
        Measure.map_congr (Demon.cleanerSavedPairLaw_snd_ae μ hc MeasurableSet.univ start n)
      _ = _ := by
        have ho : Demon.observation config (Demon.stay univ Unit) 0 0 =
            fun _ : Unit × Ω => Demon.initialObservation () (0 : Space d) := by
          funext p
          rw [Demon.observation_zero]
        rw [ho]
        simp only [Measure.map_const, measure_univ, one_smul]
  have hwin := hProcess.demon_radial_windows_le_density_failures hc (by omega)
    (Measure.dirac ()) (Measure.dirac ())
    (Demon.stay univ Unit) MeasurableSet.univ start n
    (Demon.stay univ Unit) MeasurableSet.univ 0 0 N L T ρ M v V σ
    (Demon.cleanerSavedPairLaw_fst μ hc MeasurableSet.univ start n) hσ₂
  simp only [Nat.zero_add] at hwin
  exact (hProcess.demon_prefix_error_le_radial_occupancy_windows hc hd hH1 start n T L K
    hN hNT hT hρ hη hM hJ hscale).trans
    (add_le_add (add_le_add le_rfl hwin) le_rfl)


/-- A concrete all-horizon bound. The discrepancy radius explicitly carries
the factor (n+T)^(1/d); no fixed-radius fine concatenation rate is claimed. -/
theorem UnitPoissonCountLaw.demon_prefix_error_le_radial_occupancy_radius
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {T₀ : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T₀)
    (start : Space d) (n T L K : ℕ) {N : ℕ} {ρ η M : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hNT : N ≤ T) (hT : (T : ℝ) ≤ T₀)
    (hρ : 0 < ρ) (hvol : volume (Metric.ball (0 : Space d) ρ) = d)
    (hη : 0 < η) (hM : 0 ≤ M)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    Demon.cleanerPrefixCoupling μ config univ start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * occupancyJumpRadius d (n + T) ρ * (K + 1) * (L + 1))) ≤
      (2 * Demon.radialConcentrationError d N ρ η M v V) ^ K +
        (((Measure.dirac ()).prod μ)
          {p | (Demon.observation config (Demon.stay univ Unit) start (n + (T + L)) p).2 ∈
            Demon.radialGeometryDensityFailure n N L T ρ M v V} +
          ((Measure.dirac ()).prod μ)
          {p | (Demon.observation config (Demon.stay univ Unit) 0 (T + L) p).2 ∈
            Demon.radialGeometryDensityFailure 0 N L T ρ M v V}) +
        (2 * ENNReal.ofReal (occupancyJumpEnvelope d (n + T))) := by
  have hlen : 0 < n + T := by omega
  have he : occupancyJumpError d (n + T) (occupancyJumpRadius d (n + T) ρ) ≤
      ENNReal.ofReal (occupancyJumpEnvelope d (n + T)) := by
    apply occupancyJumpError_le_envelope
    rw [occupancyJumpRadius_half_volume (by omega) hlen hvol, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    have hdR : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
    nlinarith [show (0 : ℝ) ≤ ((n + T : ℕ) : ℝ) by positivity]
  exact (hProcess.demon_prefix_error_le_radial_occupancy_density (v := v) (V := V)
    hc hd hH1 start n T L K hN hNT hT hρ hη hM
    (occupancyJumpRadius_pos d hlen hρ) hscale).trans
      (add_le_add le_rfl (mul_le_mul' le_rfl he))

end Capacity
