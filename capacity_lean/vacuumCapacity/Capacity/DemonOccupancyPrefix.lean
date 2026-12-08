import Capacity.PoissonOccupancyScale
import Capacity.DemonPrefixJump

/-! The unconditional occupancy jump estimate on the actual prefix coupling.
This removes the fresh-volume premise at the cost of a radius that grows
with the total comparison horizon. Good-window and retry inputs remain. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.demon_cleanerPrefix_pair_jump_le_marginals
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n T : ℕ)
    (J : ℝ) :
    ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | ¬ Demon.pairJumpBound config (Demon.stay D Unit) n (Demon.stay D Unit) 0 T J p} ≤
        poissonGreedyLaw μ config start (finiteJumpEvent (n + T) J) +
          poissonGreedyLaw μ config 0 (finiteJumpEvent T J) := by
  let σ := Demon.cleanerSavedPairLaw μ config D start n
  let M := σ.prod (Measure.infinitePi (fun _ : ℕ => μ))
  let γ := Demon.cleanerPrefixCoupling μ config D start n
  let A : Set (Path d × Path d) := Prod.fst ⁻¹' finiteJumpEvent (n + T) J
  let B : Set (Path d × Path d) := Prod.snd ⁻¹' finiteJumpEvent T J
  have hA : MeasurableSet A := (measurableSet_finiteJumpEvent (n + T) J).preimage measurable_fst
  have hB : MeasurableSet B := (measurableSet_finiteJumpEvent T J).preimage measurable_snd
  have hγ := hProcess.demon_cleanerPrefixCoupling_law hc hd hD start n
  have : IsProbabilityMeasure (poissonGreedyLaw μ config start) :=
    hProcess.greedyLaw_isProbabilityMeasure start
  have : IsProbabilityMeasure (poissonGreedyLaw μ config 0) := hProcess.greedyLaw_isProbabilityMeasure 0
  let := Demon.cleanerSavedPairLaw_probability μ hc hD start n
  have hsupport : ∀ᵐ p ∂M, p.1.2 = Demon.initialObservation () 0 := by
    apply (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mp
    simp only [M, Measure.map_fst_prod, measure_univ, one_smul]
    exact Demon.cleanerSavedPairLaw_snd_ae μ hc hD start n
  have ha : γ A = poissonGreedyLaw μ config start (finiteJumpEvent (n + T) J) := by
    rw [← hγ.actual_law, Measure.map_apply measurable_fst (measurableSet_finiteJumpEvent (n + T) J)]
  have hb : γ B = poissonGreedyLaw μ config 0 (finiteJumpEvent T J) := by
    rw [← hγ.fresh_law, Measure.map_apply measurable_snd (measurableSet_finiteJumpEvent T J)]
  calc
    _ ≤ M (Demon.cleanerPrefixSample config D n ⁻¹' (A ∪ B)) := by
      apply measure_mono_ae
      filter_upwards [hsupport] with p hp
      exact Demon.cleanerPrefixSample_jump_imp config D n T J p hp
    _ = γ (A ∪ B) :=
      (Measure.map_apply (Demon.measurable_cleanerPrefixSample hc hD n) (hA.union hB)).symm
    _ ≤ γ A + γ B := measure_union_le _ _
    _ = _ := by rw [ha, hb]

theorem UnitPoissonCountLaw.demon_cleanerPrefix_pair_jump_le_occupancy
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n T : ℕ)
    {J : ℝ} (hJ : 0 < J) :
    ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | ¬ Demon.pairJumpBound config (Demon.stay D Unit) n (Demon.stay D Unit) 0 T J p} ≤
        2 * occupancyJumpError d (n + T) J := by
  have hsub : finiteJumpEvent (d := d) T J ⊆ finiteJumpEvent (n + T) J :=
    fun _ ⟨i, hi, he⟩ => ⟨i, by omega, he⟩
  have h₁ := hProcess.finite_jump_probability_le_occupancy hd start (n + T) hJ
  have h₂ := (measure_mono (μ := poissonGreedyLaw μ config 0) hsub).trans
    (hProcess.finite_jump_probability_le_occupancy hd 0 (n + T) hJ)
  exact (hProcess.demon_cleanerPrefix_pair_jump_le_marginals hc hd hD start n T J).trans
    (by simpa only [two_mul] using add_le_add h₁ h₂)

/-- The canonical prefix coupling now has an explicit large-jump cost.
Only the good-time and retry-success inputs remain as probability premises. -/
theorem UnitPoissonCountLaw.demon_prefix_error_le_occupancy_jumps
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n T L : ℕ)
    (G : ℕ → Set (Demon.PairSample d Unit Unit Ω))
    (hG : ∀ t, MeasurableSet[noiseFiltration t] (G t)) (q : ℝ≥0∞)
    (hsmall : ∀ t p, t ≤ T → p ∈ G t →
      Demon.pairFailureProbability μ config D (n + t) D (0 + t) T
        (noiseRun (Demon.pairSearchSample config (Demon.stay D Unit) n (Demon.stay D Unit) 0)
          p.1 p.2 t) ≤ q)
    {J : ℝ} (hJ : 0 < J) (N : ℕ) :
    Demon.cleanerPrefixCoupling μ config D start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (N + 1) * (L + 1))) ≤
      q ^ N + ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
        {p | ¬ HasGoodWindows G L T p} +
        (2 * occupancyJumpError d (n + T) J) :=
  (hProcess.demon_cleanerPrefixCoupling_error_le hc hd hD start n T L G hG q hsmall J hJ.le N).trans
    (add_le_add le_rfl (hProcess.demon_cleanerPrefix_pair_jump_le_occupancy hc hd hD start n T hJ))

end Capacity

