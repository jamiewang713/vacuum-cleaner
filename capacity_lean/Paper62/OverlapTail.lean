import Paper62.CutLikelihood

/-! The first overlap trial in Section 4.1. The chance of hitting the
old history for the fresh walk pays for the chance of sweeping a specified
amount of it under the continuation law. -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace Capacity.Paper62

/-- The fresh walk's probability of hitting the old history equals the
continuation expectation of one minus the probability of no fill-in atom. -/
theorem fresh_hit_eq_overlap_integral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (x : Space d) (n : ℕ) (K : PoissonWindow d) :
    ((poissonGreedyLaw μ config x).map (freezePath n)) (eligibleLandings K.1 n)ᶜ =
      ∫⁻ w, 1 - ENNReal.ofReal (Real.exp (-volume.real (K.1 ∩ openSearchHistory w n)))
        ∂μ.map (fun ω => greedyPrefix x n (restrictConfiguration K.1ᶜ (config ω))) := by
  let : IsProbabilityMeasure μ := hp.isProbabilityMeasure
  let : IsProbabilityMeasure (poissonGreedyLaw μ config x) := hp.greedyLaw_isProbabilityMeasure x
  let ρ := (poissonGreedyLaw μ config x).map (freezePath n)
  let : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map (measurable_freezePath n).aemeasurable
  let V (ω : Ω) := greedyPrefix x n (restrictConfiguration K.1ᶜ (config ω))
  have hv : AEMeasurable V μ := by
    have h : NullMeasurable V μ := (measurable_greedyPrefix x n).comp
      ((measurable_restrictConfiguration _ K.2.1.compl).comp hp.configuration_measurable_completion)
    exact h.aemeasurable
  let ν := μ.map V
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hv
  let f (w : Path d) := ENNReal.ofReal (Real.exp (-volume.real (K.1 ∩ openSearchHistory w n)))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_overlapVolume K.2.1 n).neg)
  have hw := measurable_cutLikelihood K.2.1 n
  have hν : ν = ρ.withDensity (cutLikelihood K.1 n) := by
    ext1 A hA
    rw [withDensity_apply _ hA, show ν A = μ (V ⁻¹' A) from Measure.map_apply_of_aemeasurable hv hA]
    exact exterior_prefix_likelihood hp hd x n K hA
  have hE := measurableSet_eligibleLandings K.2.1 n
  have hcancel (w : Path d) : cutLikelihood K.1 n w * f w =
      (eligibleLandings K.1 n).indicator (fun _ => (1 : ℝ≥0∞)) w := by
    by_cases he : w ∈ eligibleLandings K.1 n
    · simp only [cutLikelihood, f, indicator_of_mem he, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    · simp [cutLikelihood, he]
  have hInt : ∫⁻ w, f w ∂ν = ρ (eligibleLandings K.1 n) := by
    rw [hν, lintegral_withDensity_eq_lintegral_mul ρ hw hf]
    simp only [Pi.mul_apply, hcancel, lintegral_indicator_const hE, one_mul]
  have hf_le : ∀ w, f w ≤ 1 := fun w => ENNReal.ofReal_le_one.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
  change ρ _ = ∫⁻ w, 1 - f w ∂ν
  rw [lintegral_sub hf (hInt ▸ measure_ne_top _ _) (.of_forall hf_le),
    hInt, prob_compl_eq_one_sub hE]
  simp

/-- Valid for every threshold. Taking `r = 1` gives the denominator
`1 - exp(-1)` in the overlap estimate on page 12. -/
theorem overlap_tail_le_fresh_hit {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (x : Space d) (n : ℕ) (K : PoissonWindow d) (r : ℝ) :
    (1 - ENNReal.ofReal (Real.exp (-r))) *
        (μ.map (fun ω => greedyPrefix x n (restrictConfiguration K.1ᶜ (config ω))))
          {w | r ≤ volume.real (K.1 ∩ openSearchHistory w n)} ≤
      ((poissonGreedyLaw μ config x).map (freezePath n)) (eligibleLandings K.1 n)ᶜ := by
  rw [fresh_hit_eq_overlap_integral hp hd x n K]
  let ν := μ.map (fun ω => greedyPrefix x n (restrictConfiguration K.1ᶜ (config ω)))
  let f (w : Path d) := 1 - ENNReal.ofReal (Real.exp (-volume.real (K.1 ∩ openSearchHistory w n)))
  have hm : Measurable f := measurable_const.sub (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_overlapVolume K.2.1 n).neg))
  let a := 1 - ENNReal.ofReal (Real.exp (-r))
  have hsub : {w : Path d | r ≤ volume.real (K.1 ∩ openSearchHistory w n)} ⊆ {w | a ≤ f w} :=
    fun _ hw => tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hw))) 1
  exact (mul_le_mul_right (measure_mono (μ := ν) hsub) a).trans
    (mul_meas_ge_le_lintegral (μ := ν) hm a)

end Capacity.Paper62
