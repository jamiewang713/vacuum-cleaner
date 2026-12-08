import Capacity.FreshVolumeHeaviness
import Capacity.DemonPrefixJump

/-! Replace the horizon-quadratic comparison cost in the prefix coupling by
a linear void cost and the actual fresh-volume-deficit probabilities. Only
the comparison window's jumps are charged; its retained history includes the
whole prefix. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

theorem cleanerPrefixSample_jump_window_imp {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (D : Set (Space d)) (n T : ℕ) (J : ℝ)
    (p : PairSample d Unit Unit Ω) (ho : p.1.2 = initialObservation () 0)
    (hbad : ¬ pairJumpBound config (stay D Unit) n (stay D Unit) 0 T J p) :
    (cleanerPrefixSample config D n p).1 ∈ jumpWindow n T J ∨
      (cleanerPrefixSample config D n p).2 ∈ jumpWindow 0 T J := by
  by_contra hgood
  apply hbad
  intro k hk
  constructor
  · have h : dist ((cleanerPrefixSample config D n p).1 (n + k))
        ((cleanerPrefixSample config D n p).1 (n + (k + 1))) < J := by
      apply lt_of_not_ge
      intro hj
      apply hgood
      exact Or.inl ⟨k, hk, by simpa only [Nat.add_assoc] using hj⟩
    simpa only [cleanerPrefixSample, completedSamplePath_suffix] using h.le
  · have h : dist ((cleanerPrefixSample config D n p).2 k)
        ((cleanerPrefixSample config D n p).2 (k + 1)) < J := by
      apply lt_of_not_ge
      exact fun hj => hgood (Or.inr ⟨k, hk, by simpa only [Nat.zero_add] using hj⟩)
    simpa only [cleanerPrefixSample, referenceSample, ho] using h.le

end Demon

theorem UnitPoissonCountLaw.demon_prefix_pair_jump_le_marginals
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n T : ℕ) (J : ℝ) :
    ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | ¬ Demon.pairJumpBound config (Demon.stay D Unit) n (Demon.stay D Unit) 0 T J p} ≤
        poissonGreedyLaw μ config start (jumpWindow n T J) +
          poissonGreedyLaw μ config 0 (jumpWindow 0 T J) := by
  let σ := Demon.cleanerSavedPairLaw μ config D start n
  let M := σ.prod (Measure.infinitePi (fun _ : ℕ => μ))
  let γ := Demon.cleanerPrefixCoupling μ config D start n
  let A : Set (Path d × Path d) := Prod.fst ⁻¹' jumpWindow n T J
  let B : Set (Path d × Path d) := Prod.snd ⁻¹' jumpWindow 0 T J
  have hA : MeasurableSet A := (measurableSet_jumpWindow n T J).preimage measurable_fst
  have hB : MeasurableSet B := (measurableSet_jumpWindow 0 T J).preimage measurable_snd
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
  have ha : γ A = poissonGreedyLaw μ config start (jumpWindow n T J) := by
    rw [← hγ.actual_law, Measure.map_apply measurable_fst (measurableSet_jumpWindow n T J)]
  have hb : γ B = poissonGreedyLaw μ config 0 (jumpWindow 0 T J) := by
    rw [← hγ.fresh_law, Measure.map_apply measurable_snd (measurableSet_jumpWindow 0 T J)]
  calc
    _ ≤ M (Demon.cleanerPrefixSample config D n ⁻¹' (A ∪ B)) := by
      apply measure_mono_ae
      filter_upwards [hsupport] with p hp
      exact Demon.cleanerPrefixSample_jump_window_imp config D n T J p hp
    _ = γ (A ∪ B) :=
      (Measure.map_apply (Demon.measurable_cleanerPrefixSample hc hD n) (hA.union hB)).symm
    _ ≤ γ A + γ B := measure_union_le _ _
    _ = _ := by rw [ha, hb]

theorem UnitPoissonCountLaw.demon_prefix_pair_jump_le_fresh_volume
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n T : ℕ) (J a : ℝ) :
    ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | ¬ Demon.pairJumpBound config (Demon.stay D Unit) n (Demon.stay D Unit) 0 T J p} ≤
        poissonGreedyLaw μ config start (freshVolumeDeficit n T J a) +
          poissonGreedyLaw μ config 0 (freshVolumeDeficit 0 T J a) +
          2 * (T : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a)) := by
  apply (hProcess.demon_prefix_pair_jump_le_marginals hc hd hD start n T J).trans
  have h := add_le_add (hProcess.jump_window_le_fresh_volume_deficit hc hd start n T J a)
    (hProcess.jump_window_le_fresh_volume_deficit hc hd 0 0 T J a)
  convert h using 1
  ring

theorem UnitPoissonCountLaw.demon_prefix_pair_jump_le_heavy
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n T : ℕ)
    (J : ℝ) (h : ℝ → ℝ≥0∞)
    (hh : h J ≤ volume (Metric.ball (0 : Space d) J) / 2) :
    ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | ¬ Demon.pairJumpBound config (Demon.stay D Unit) n (Demon.stay D Unit) 0 T J p} ≤
        poissonGreedyLaw μ config start (heavyJumpWindow h n T J) +
          poissonGreedyLaw μ config 0 (heavyJumpWindow h 0 T J) +
          2 * (T : ℝ≥0∞) * ENNReal.ofReal
            (Real.exp (-(volume (Metric.ball (0 : Space d) J)).toReal / 2)) := by
  apply (hProcess.demon_prefix_pair_jump_le_marginals hc hd hD start n T J).trans
  have hbound := add_le_add (hProcess.jump_window_le_heavy_event hc hd start h n T J hh)
    (hProcess.jump_window_le_heavy_event hc hd 0 h 0 T J hh)
  convert hbound using 1
  ring

theorem UnitPoissonCountLaw.demon_prefix_pair_jump_le_fresh_volume_log
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n T : ℕ)
    (hT : 0 < T) (J a s : ℝ) (ha : Real.log (2 * (T : ℝ)) + s ≤ a) :
    ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | ¬ Demon.pairJumpBound config (Demon.stay D Unit) n (Demon.stay D Unit) 0 T J p} ≤
        poissonGreedyLaw μ config start (freshVolumeDeficit n T J a) +
          poissonGreedyLaw μ config 0 (freshVolumeDeficit 0 T J a) +
          ENNReal.ofReal (Real.exp (-s)) := by
  apply (hProcess.demon_prefix_pair_jump_le_fresh_volume hc hd hD start n T J a).trans
  apply add_le_add le_rfl
  have h := linear_void_cost_le (m := 2 * T) (by omega) (a := a) (s := s)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using ha)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- The remaining large-jump input is now a geometric deficit event at the
tested radius, with a linear-in-T void cost valid for arbitrarily large T. -/
theorem UnitPoissonCountLaw.demon_prefix_error_le_fresh_volume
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
    (J : ℝ) (hJ : 0 ≤ J) (K : ℕ) (a : ℝ) :
    Demon.cleanerPrefixCoupling μ config D start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (K + 1) * (L + 1))) ≤
      q ^ K + ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
        {p | ¬ HasGoodWindows G L T p} +
        (poissonGreedyLaw μ config start (freshVolumeDeficit n T J a) +
          poissonGreedyLaw μ config 0 (freshVolumeDeficit 0 T J a) +
          2 * (T : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a))) :=
  (hProcess.demon_cleanerPrefixCoupling_error_le hc hd hD start n T L G hG q hsmall J hJ K).trans
    (add_le_add le_rfl (hProcess.demon_prefix_pair_jump_le_fresh_volume hc hd hD start n T J a))

end Capacity
