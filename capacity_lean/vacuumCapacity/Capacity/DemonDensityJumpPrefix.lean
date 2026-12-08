import Capacity.DemonDensityJumpScale
import Capacity.DemonLocalRadialDensity
import Capacity.DemonRadialOccupancy

/-! The prefix coupling with jump control derived from radial good-time
density itself. No separate probabilistic fresh-volume premise remains.
The discrepancy is O(B * K * L^2), with B independent of elapsed time. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity
namespace Demon

theorem radialHistoryGeometryCount_shift {d : ℕ} (r : Record d) (n N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) (s L : ℕ) :
    radialHistoryGeometryCount r n N ρ M v V s L =
      radialHistoryGeometryCount r 0 N ρ M v V (n + s) L := by
  unfold radialHistoryGeometryCount
  apply Finset.card_bij (fun t _ => n + t)
  · intro t ht
    obtain ⟨ht, hg⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ?_, ?_⟩
    · have := Finset.mem_Ioc.mp ht
      omega
    · simpa only [Nat.zero_add] using hg
  · intro t ht u hu heq
    omega
  · intro t ht
    obtain ⟨ht, hg⟩ := Finset.mem_filter.mp ht
    have ht' := Finset.mem_Ioc.mp ht
    refine ⟨t - n, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega), ?_⟩, by omega⟩
    simpa only [Nat.add_sub_of_le (show n ≤ t by omega), Nat.zero_add] using hg

theorem radialGeometryDensityFailure_subset_global {d : ℕ} (n N L T m : ℕ)
    (hm : n + T ≤ m) (ρ M : ℝ) (v V : ℝ≥0∞) :
    radialGeometryDensityFailure (d := d) n N L T ρ M v V ⊆
      radialGeometryDensityFailure 0 N L m ρ M v V := by
  rintro r ⟨s, hs, hb⟩
  refine ⟨n + s, by omega, ?_⟩
  rwa [← radialHistoryGeometryCount_shift r n N ρ M v V s L]

def radialDensityProbability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (start : Space d)
    (N L m : ℕ) (ρ M : ℝ) (v V : ℝ≥0∞) : ℝ≥0∞ :=
  poissonGreedyLaw μ config start {w | (w, w) ∈ radialGeometryDensityFailure 0 N L m ρ M v V}

end Demon

theorem UnitPoissonCountLaw.stay_radial_density_le_global
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n N L T m : ℕ) (hm : n + T ≤ m)
    (ρ M : ℝ) (v V : ℝ≥0∞) :
    ((Measure.dirac ()).prod μ)
      {p | (Demon.observation config (Demon.stay univ Unit) start (n + (T + L)) p).2 ∈
        Demon.radialGeometryDensityFailure n N L T ρ M v V} ≤
      Demon.radialDensityProbability μ config start N L m ρ M v V := by
  rw [hProcess.stay_observation_event_law hc hd MeasurableSet.univ start (n + (T + L))
    (Demon.measurableSet_radialGeometryDensityFailure n N L T ρ M v V)
    (fun r => Demon.radialGeometryDensityFailure_observed_iff r n N L T (n + (T + L))
      le_rfl ρ M v V)]
  exact measure_mono (fun _ h => Demon.radialGeometryDensityFailure_subset_global n N L T m hm ρ M v V h)

theorem UnitPoissonCountLaw.demon_radial_windows_le_global_density
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n N L T : ℕ) (ρ M : ℝ) (v V : ℝ≥0∞) :
    ((Demon.cleanerSavedPairLaw μ config univ start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | ¬ HasGoodWindows (Demon.pairRadialGood config (Demon.stay univ Unit) n
        (Demon.stay univ Unit) 0 N ρ M v V) L T p} ≤
      Demon.radialDensityProbability μ config start N L (n + T) ρ M v V +
        Demon.radialDensityProbability μ config 0 N L (n + T) ρ M v V := by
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
  have h := hProcess.demon_radial_windows_le_density_failures hc hd (Measure.dirac ()) (Measure.dirac ())
    (Demon.stay univ Unit) MeasurableSet.univ start n (Demon.stay univ Unit) MeasurableSet.univ
    0 0 N L T ρ M v V σ (Demon.cleanerSavedPairLaw_fst μ hc MeasurableSet.univ start n) hσ₂
  exact h.trans (add_le_add
    (hProcess.stay_radial_density_le_global hc hd start n N L T (n + T) le_rfl ρ M v V)
    (hProcess.stay_radial_density_le_global hc hd 0 0 N L T (n + T) (by omega) ρ M v V))

theorem UnitPoissonCountLaw.demon_prefix_error_le_radial_density_and_jumps
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {T₀ : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T₀)
    (start : Space d) (n T L K : ℕ) {N : ℕ} {ρ η M J : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hNT : N ≤ T) (hT : (T : ℝ) ≤ T₀)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    Demon.cleanerPrefixCoupling μ config univ start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (K + 1) * (L + 1))) ≤
      (2 * Demon.radialConcentrationError d N ρ η M v V) ^ K +
        (Demon.radialDensityProbability μ config start N L (n + T) ρ M v V +
          Demon.radialDensityProbability μ config 0 N L (n + T) ρ M v V) +
        (poissonGreedyLaw μ config start (finiteJumpEvent (n + T) J) +
          poissonGreedyLaw μ config 0 (finiteJumpEvent T J)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have h := hProcess.demon_cleanerPrefixCoupling_error_le hc (by omega) MeasurableSet.univ start n T L
    (Demon.pairRadialGood config (Demon.stay univ Unit) n (Demon.stay univ Unit) 0 N ρ M v V)
    (Demon.pairRadialGood_measurable_past hc (Demon.stay univ Unit) MeasurableSet.univ n
      (Demon.stay univ Unit) MeasurableSet.univ 0 N ρ M v V (Classical.ofNonempty : Ω))
    (2 * Demon.radialConcentrationError d N ρ η M v V) ?_ J hJ K
  · exact h.trans (add_le_add
      (add_le_add le_rfl (hProcess.demon_radial_windows_le_global_density hc (by omega) start n N L T ρ M v V))
      (hProcess.demon_cleanerPrefix_pair_jump_le_marginals hc (by omega) MeasurableSet.univ start n T J))
  · intro t p _ hp
    let o := noiseRun (Demon.pairSearchSample config (Demon.stay univ Unit) n (Demon.stay univ Unit) 0)
      p.1 p.2 t
    have hg : Demon.RadialHistoryGeometry o.1.2 (n + t) N ρ M v V ∧
        Demon.RadialHistoryGeometry o.2.2 (0 + t) N ρ M v V := hp
    have htotal : N + (T - N) = T := Nat.add_sub_of_le hNT
    have hsmall := hProcess.demon_pair_failure_univ_le_radial_concentration hd hH1 o (n + t) (0 + t)
      (H := T - N) hN (by simpa only [htotal] using hT) hρ hη hM hscale hg.1 hg.2
    simpa only [htotal] using hsmall

/-- The coupling discrepancy grows quadratically in the good-time gap L,
with no factor (n+T)^(1/d). Only the actual density probabilities remain. -/
theorem UnitPoissonCountLaw.demon_prefix_error_eventually_linear_gap
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {N : ℕ} {ρ M : ℝ} (hN : 0 < N) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hvol : volume (ball (0 : Space d) ρ) = d)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℕ in atTop,
      ∀ (start : Space d) (n T K : ℕ) (η : ℝ) (v V : ℝ≥0∞) (T₀ : ℝ),
      RadialH1 (poissonGreedyLaw μ config) T₀ → N ≤ T → (T : ℝ) ≤ T₀ → 0 < η →
      Demon.cleanerPrefixCoupling μ config univ start n
        (prefixDiscrepancy n (n + T)
          (fun _ => 2 * (B * ((L : ℝ) + 2)) * (K + 1) * (L + 1))) ≤
        (2 * Demon.radialConcentrationError d N ρ η M v V) ^ K +
          2 * (Demon.radialDensityProbability μ config start N L (n + T) ρ M v V +
            Demon.radialDensityProbability μ config 0 N L (n + T) ρ M v V) +
          2 * ((n + T + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(L : ℝ) / 2)) := by
  obtain ⟨B, hB, hevent⟩ := hProcess.exists_linear_density_jump_bound hc (by omega) hρ hM hvol N
  refine ⟨B, hB, hevent.mono ?_⟩
  intro L hjump start n T K η v V T₀ hH1 hNT hT hη
  have h₁ := hjump start (n + T) v V
  have h₂ := (measure_mono (μ := poissonGreedyLaw μ config 0)
    (show finiteJumpEvent T (B * ((L : ℝ) + 2)) ⊆ finiteJumpEvent (n + T) (B * ((L : ℝ) + 2)) from
      fun _ ⟨i, hi, h⟩ => ⟨i, by omega, h⟩)).trans (hjump 0 (n + T) v V)
  have h := hProcess.demon_prefix_error_le_radial_density_and_jumps (v := v) (V := V)
    hc hd hH1 start n T L K hN hNT hT hρ hη hM (by positivity : 0 ≤ B * ((L : ℝ) + 2)) hscale
  apply h.trans
  apply (add_le_add le_rfl (add_le_add h₁ h₂)).trans_eq
  unfold Demon.radialDensityProbability
  ring

end Capacity
