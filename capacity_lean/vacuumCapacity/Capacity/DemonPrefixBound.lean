import Capacity.DemonPrefixCoupling

/-! Transfer the retry estimate to the prefix-preserving coupling itself.
The resulting HasPrefixConcatenationAt witness carries the exact law and the
conditional quantitative bound on one and the same probability measure. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

theorem cleanerPrefixSample_dist_suffix {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (D : Set (Space d)) (n : ℕ)
    (p : PairSample d Unit Unit Ω) (ho : p.1.2 = initialObservation () 0)
    (t : ℕ) (ht : 1 ≤ t) :
    dist ((cleanerPrefixSample config D n p).1 (n + t))
      (prefixJoin n (cleanerPrefixSample config D n p) (n + t)) =
      dist (pairDifference config (stay D Unit) n (stay D Unit) 0 p t)
        (pairDifference config (stay D Unit) n (stay D Unit) 0 p 0) := by
  rw [prefixJoin_eq_suffix n _ ht]
  change dist (completedSamplePath config (stay D Unit) n p.1.1 p.2 (n + t))
      (completedSamplePath config (stay D Unit) n p.1.1 p.2 n + referenceSample config D (0, p.2) t) = _
  rw [completedSamplePath_suffix, completedSamplePath_prefix config (stay D Unit) n p.1.1 p.2 le_rfl]
  have href : referenceSample config D (0, p.2) t = samplePath config (stay D Unit) 0 p.1.2 p.2 t := by
    rw [ho]
    rfl
  rw [href, dist_eq_norm, dist_eq_norm]
  unfold pairDifference
  have hx : samplePath config (stay D Unit) n p.1.1 p.2 0 = p.1.1.2.2 n := by
    simp only [samplePath, commonStepRun, Nat.add_zero]
  have hz : samplePath config (stay D Unit) 0 p.1.2 p.2 0 = 0 := by
    rw [ho]
    rfl
  rw [hx, hz]
  congr 1
  abel

theorem cleanerPrefixSample_discrepancy_imp {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (D : Set (Space d)) (n T : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (p : PairSample d Unit Unit Ω) (ho : p.1.2 = initialObservation () 0)
    (hp : cleanerPrefixSample config D n p ∈ prefixDiscrepancy n (n + T) (fun _ => b)) :
    p ∈ pairIncrementDiscrepancy config (stay D Unit) n (stay D Unit) 0 T b := by
  obtain ⟨k, hk, herr⟩ := hp
  by_cases hkn : k ≤ n
  · rw [prefixJoin_eq_prefix n _ hkn, dist_self] at herr
    exact False.elim ((not_lt_of_ge hb) herr)
  · have heq : n + (k - n) = k := by omega
    have hpos : 1 ≤ k - n := by omega
    change b < dist ((cleanerPrefixSample config D n p).1 k)
      (prefixJoin n (cleanerPrefixSample config D n p) k) at herr
    rw [← heq, cleanerPrefixSample_dist_suffix config D n p ho (k - n) hpos] at herr
    exact ⟨k - n, by omega, herr⟩

end Demon

theorem UnitPoissonCountLaw.demon_cleanerPrefixCoupling_error_le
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
    (J : ℝ) (hJ : 0 ≤ J) (N : ℕ) :
    Demon.cleanerPrefixCoupling μ config D start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (N + 1) * (L + 1))) ≤
      q ^ N + ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
        {p | ¬ HasGoodWindows G L T p} +
      ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
        {p | ¬ Demon.pairJumpBound config (Demon.stay D Unit) n (Demon.stay D Unit) 0 T J p} := by
  let σ := Demon.cleanerSavedPairLaw μ config D start n
  let M := σ.prod (Measure.infinitePi (fun _ : ℕ => μ))
  let := Demon.cleanerSavedPairLaw_probability μ hc hD start n
  have hsupport : ∀ᵐ p ∂M, p.1.2 = Demon.initialObservation () 0 := by
    apply (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mp
    simp only [M, Measure.map_fst_prod, measure_univ, one_smul]
    exact Demon.cleanerSavedPairLaw_snd_ae μ hc hD start n
  rw [Demon.cleanerPrefixCoupling, Measure.map_apply (Demon.measurable_cleanerPrefixSample hc hD n)
    (measurableSet_prefixDiscrepancy n (n + T) _)]
  have hsub : (Demon.cleanerPrefixSample config D n ⁻¹'
      prefixDiscrepancy n (n + T) (fun _ => 2 * J * (N + 1) * (L + 1))) ≤ᵐ[M]
      Demon.pairIncrementDiscrepancy config (Demon.stay D Unit) n (Demon.stay D Unit) 0 T
        (2 * J * (N + 1) * (L + 1)) := by
    filter_upwards [hsupport] with p hp
    exact Demon.cleanerPrefixSample_discrepancy_imp config D n T (by positivity) p hp
  exact (measure_mono_ae hsub).trans
    (hProcess.demon_concatenation_error_le hc hd (Demon.stay D Unit) hD n (Demon.stay D Unit) hD 0 T L
      σ G hG q hsmall J hJ N)

theorem UnitPoissonCountLaw.has_prefixConcatenationAt_of_demon_estimates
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
    (J : ℝ) (hJ : 0 ≤ J) (N : ℕ) (εW εJ : ℝ≥0∞)
    (hwin : ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | ¬ HasGoodWindows G L T p} ≤ εW)
    (hjump : ((Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | ¬ Demon.pairJumpBound config (Demon.stay D Unit) n (Demon.stay D Unit) 0 T J p} ≤ εJ) :
    HasPrefixConcatenationAt (poissonGreedyLaw μ config) start n T
      (fun _ => 2 * J * (N + 1) * (L + 1)) (q ^ N + εW + εJ) := by
  refine ⟨Demon.cleanerPrefixCoupling μ config D start n,
    hProcess.demon_cleanerPrefixCoupling_law hc hd hD start n, ?_⟩
  exact (hProcess.demon_cleanerPrefixCoupling_error_le hc hd hD start n T L G hG q hsmall J hJ N).trans
    (add_le_add (add_le_add le_rfl hwin) hjump)

end Capacity
