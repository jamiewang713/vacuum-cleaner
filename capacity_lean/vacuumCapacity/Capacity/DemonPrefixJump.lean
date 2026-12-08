import Capacity.FinitePoissonExit
import Capacity.DemonPrefixBound

/-! The large-jump error on the actual saved-prefix coupling is bounded by
the proved finite Poisson comparison. The bound is unconditional but grows
quadratically in the horizon; it is not a uniform long-time jump estimate. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem PrefixConcatenationLaw.fresh_law {d : ℕ} {law : Parameters.FreshLaw d}
    {start : Space d} {n : ℕ} {γ : Measure (Path d × Path d)}
    [IsProbabilityMeasure (law start)] [IsProbabilityMeasure (law 0)]
    (h : PrefixConcatenationLaw law start n γ) : γ.map Prod.snd = law 0 := by
  have hm : Measurable (fun p : Path d × Path d => (freezePath n p.1, p.2)) :=
    ((measurable_freezePath n).comp measurable_fst).prodMk measurable_snd
  have : IsProbabilityMeasure ((law start).map (freezePath n)) :=
    Measure.isProbabilityMeasure_map (measurable_freezePath n).aemeasurable
  calc
    _ = (γ.map (fun p => (freezePath n p.1, p.2))).map Prod.snd := by
      rw [Measure.map_map measurable_snd hm]
      rfl
    _ = _ := by simp only [h.prefix_suffix_law, Measure.map_snd_prod, measure_univ, one_smul]

namespace Demon

theorem cleanerPrefixSample_jump_imp {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (D : Set (Space d)) (n T : ℕ) (J : ℝ)
    (p : PairSample d Unit Unit Ω) (ho : p.1.2 = initialObservation () 0)
    (hbad : ¬ pairJumpBound config (stay D Unit) n (stay D Unit) 0 T J p) :
    (cleanerPrefixSample config D n p).1 ∈ finiteJumpEvent (n + T) J ∨
      (cleanerPrefixSample config D n p).2 ∈ finiteJumpEvent T J := by
  by_contra hgood
  apply hbad
  intro k hk
  constructor
  · have h : dist ((cleanerPrefixSample config D n p).1 (n + k))
        ((cleanerPrefixSample config D n p).1 (n + (k + 1))) < J := by
      apply lt_of_not_ge
      intro hj
      apply hgood
      exact Or.inl ⟨n + k, by omega, by simpa only [Nat.add_assoc] using hj⟩
    simpa only [cleanerPrefixSample, completedSamplePath_suffix] using h.le
  · have h : dist ((cleanerPrefixSample config D n p).2 k)
        ((cleanerPrefixSample config D n p).2 (k + 1)) < J := by
      apply lt_of_not_ge
      exact fun hj => hgood (Or.inr ⟨k, hk, hj⟩)
    simpa only [cleanerPrefixSample, referenceSample, ho] using h.le

end Demon

theorem UnitPoissonCountLaw.demon_cleanerPrefix_pair_jump_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n T : ℕ)
    {J : ℝ} (hJ : 0 < J) :
    ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | ¬ Demon.pairJumpBound config (Demon.stay D Unit) n (Demon.stay D Unit) 0 T J p} ≤
        finiteComparisonError d (n + T) J + finiteComparisonError d T J := by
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
    _ ≤ _ := by
      rw [ha, hb]
      exact add_le_add (hProcess.finite_jump_probability_le hd start (n + T) hJ)
        (hProcess.finite_jump_probability_le hd 0 T hJ)

/-- The canonical prefix coupling now has an explicit large-jump cost.
Only the good-time and retry-success inputs remain as probability premises. -/
theorem UnitPoissonCountLaw.demon_prefix_error_le_explicit_jumps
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
        (finiteComparisonError d (n + T) J + finiteComparisonError d T J) :=
  (hProcess.demon_cleanerPrefixCoupling_error_le hc hd hD start n T L G hG q hsmall J hJ.le N).trans
    (add_le_add le_rfl (hProcess.demon_cleanerPrefix_pair_jump_le hc hd hD start n T hJ))

end Capacity
