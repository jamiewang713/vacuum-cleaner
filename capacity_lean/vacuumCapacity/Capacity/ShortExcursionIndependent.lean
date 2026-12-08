import Capacity.ShortExcursionTranslated

/-! Short confinement under the independent reference law, and its first-step
decomposition. These are used before conditioning an entrance on avoidance. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Capacity

theorem UnitPoissonCountLaw.finite_event_le_reference_add_error
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {A : Set (Path d)} (hA : MeasurableSet A)
    (hprefix : ∀ v, freezePath n v ∈ A ↔ v ∈ A) :
    poissonGreedyLaw μ config start A ≤
      iidReferencePathLaw (poissonFirstJumpLaw μ config) start n A +
        finiteComparisonError d n ρ := by
  obtain ⟨γ, _, ha, hr, he⟩ := hProcess.exists_finite_reference_coupling hd start n hρ
  have hactual : γ (Prod.fst ⁻¹' A) = poissonGreedyLaw μ config start A := by
    rw [← Measure.map_apply measurable_fst hA, ha,
      Measure.map_apply (measurable_freezePath n) hA]
    congr 1
    ext v
    exact hprefix v
  have href : γ (Prod.snd ⁻¹' A) =
      iidReferencePathLaw (poissonFirstJumpLaw μ config) start n A := by
    rw [← Measure.map_apply measurable_snd hA, hr]
  have hsub : (Prod.fst ⁻¹' A : Set (Path d × Path d)) ⊆
      Prod.snd ⁻¹' A ∪ comparisonBad n ρ := by
    intro p hp
    by_cases hb : p ∈ comparisonBad n ρ
    · exact Or.inr hb
    left
    have heq : freezePath n p.1 = freezePath n p.2 := by
      funext k
      exact not_not.mp (fun h => hb (Or.inl ⟨min k n, min_le_right _ _, h⟩))
    exact (hprefix p.2).mp (heq ▸ (hprefix p.1).mpr hp)
  rw [← hactual]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (by rw [href]; exact add_le_add le_rfl he))

theorem iidReferencePathLaw_translate {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (z : Space d) (n : ℕ) :
    (iidReferencePathLaw ν 0 n).map (fun v k => z + v k) =
      iidReferencePathLaw ν z n := by
  rw [iidReferencePathLaw_eq_product_map, iidReferencePathLaw_eq_product_map,
    Measure.map_map (by fun_prop) (measurable_finiteIncrementPath 0 n)]
  congr 1
  funext a k
  simp [finiteIncrementPath]

/-- Uniform short confinement for the independent reference walk. The error
of replacing the original cleaner by this walk is absorbed explicitly. -/
theorem short_reference_confinement_eventually :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (config : Ω → Configuration d),
      UnitPoissonCountLaw μ config → ∀ n : ℕ,
        (shortScaleRadius d / d) ^ 2 / 2 ≤ (n : ℝ) →
        (n : ℝ) ≤ (shortScaleRadius d / d) ^ 2 →
        ∀ x z : Space d, z ∈ ball x (shortScaleRadius d) →
          ENNReal.ofReal (c / shortScaleRadius d) ≤
            iidReferencePathLaw (poissonFirstJumpLaw μ config) z n
              (shortBallExcursion x (shortScaleRadius d) n) := by
  obtain ⟨c, hc, hconf⟩ := short_confinement_eventually
  refine ⟨c / 2, by positivity, ?_⟩
  have herr := shortScaleErrorEnvelope_scaled_tendsto.eventually
    (gt_mem_nhds (by positivity : 0 < c / 2))
  filter_upwards [hconf, herr, eventually_ge_atTop 1]
    with d hconf herr hd Ω _ μ config hProcess n hnlo hnhi x z hz
  have hrpos := shortScaleRadius_pos d
  have hactual := hconf μ config hProcess n hnlo hnhi (z - x)
    (by simpa only [mem_ball, dist_eq_norm] using hz)
  rw [← hProcess.shortBallExcursion_translation x z] at hactual
  obtain ⟨ρ, hρ, hvol⟩ := exists_ball_radius_of_volume (by omega : 0 < d)
    (M := (d : ℝ)) (by exact_mod_cast (by omega : 0 < d))
  rw [ENNReal.ofReal_natCast] at hvol
  have he : finiteComparisonError d n ρ ≤ ENNReal.ofReal (c / (2 * shortScaleRadius d)) := by
    apply le_trans (le_add_left le_rfl : finiteComparisonError d n ρ ≤
      shortEnvelopeCost d n 32 ρ + finiteComparisonError d n ρ)
    apply (shortScale_errors_le_envelope (shortScale_time_upper hd hnhi) hvol).trans
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity : 0 < 2 * shortScaleRadius d)).mpr
    nlinarith
  have hcompare := hProcess.finite_event_le_reference_add_error (by omega) z n hρ
    (measurableSet_shortBallExcursion x (shortScaleRadius d) n)
    (shortBallExcursion_freeze x (shortScaleRadius d) n)
  have hsum : ENNReal.ofReal ((c / 2) / shortScaleRadius d) +
      ENNReal.ofReal (c / (2 * shortScaleRadius d)) =
        ENNReal.ofReal (c / shortScaleRadius d) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hh := hactual.trans (hcompare.trans (add_le_add le_rfl he))
  rw [← hsum] at hh
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hh

/-- First-step integration under the iid law. The subsequent confinement
estimate is uniform in the random first endpoint; no restart assertion for
the cleaner is made here. -/
theorem iidReferencePathLaw_first_confinement_lower
    {d : ℕ} (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (x z : Space d) (r : ℝ) (n : ℕ) (hz : z ∈ ball x r)
    {F : Set (Space d)} (hF : MeasurableSet F) {a b : ℝ≥0∞}
    (hfirst : a ≤ ν {y | z + y ∈ ball x r ∧ z + y ∉ F})
    (hconf : ∀ w ∈ ball x r,
      b ≤ iidReferencePathLaw ν w n (shortBallExcursion x r n)) :
    a * b ≤ iidReferencePathLaw ν z (n + 1)
      (shortBallExcursion x r (n + 1) ∩ {v | v 1 ∉ F}) := by
  have := iidReferencePathLaw_probability ν (0 : Space d) n
  let A := {y : Space d | z + y ∈ ball x r ∧ z + y ∉ F}
  have hA : MeasurableSet A :=
    (isOpen_ball.measurableSet.preimage (by fun_prop)).inter
      (hF.compl.preimage (by fun_prop))
  let Q : Set (Space d × Path d) :=
    {p | p.1 ∈ A ∧ (fun k => z + p.1 + p.2 k) ∈ shortBallExcursion x r n}
  have hQ : MeasurableSet Q := (hA.preimage measurable_fst).inter
    ((measurableSet_shortBallExcursion x r n).preimage (by fun_prop))
  have hread : Measurable (fun v : Path d => (v 1 - z, referenceAfterFirst v)) := by
    exact ((measurable_pi_apply 1).sub measurable_const).prodMk measurable_referenceAfterFirst
  have hlower : ν A * b ≤ (ν.prod (iidReferencePathLaw ν 0 n)) Q := by
    rw [Measure.prod_apply hQ]
    calc
      _ = ∫⁻ y, A.indicator (fun _ => b) y ∂ν := by
        rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ _ := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ A
        · rw [indicator_of_mem hy]
          change b ≤ (iidReferencePathLaw ν 0 n) ((fun v => (y, v)) ⁻¹' Q)
          have hfiber : (fun v => (y, v)) ⁻¹' Q =
              (fun v k => (z + y) + v k) ⁻¹' shortBallExcursion x r n := by
            ext v
            simp [Q, hy]
          rw [hfiber, ← Measure.map_apply (by fun_prop)
            (measurableSet_shortBallExcursion x r n), iidReferencePathLaw_translate]
          exact hconf (z + y) hy.1
        · simp [hy]
  have hmap := congrArg (fun m : Measure (Space d × Path d) => m Q)
    (iidReferencePathLaw_first_tail ν z n)
  rw [Measure.map_apply hread hQ] at hmap
  rw [← hmap] at hlower
  apply (mul_le_mul' hfirst le_rfl).trans (hlower.trans _)
  apply measure_mono_ae
  filter_upwards [iidReferencePathLaw_initial_ae ν z (n + 1)] with v hv0
  intro hv
  have htail : ∀ k, z + (v 1 - z) + referenceAfterFirst v k = v (k + 1) := by
    intro k
    unfold referenceAfterFirst
    abel
  have hbody : ∀ k ≤ n, v (k + 1) ∈ ball x r := by
    intro k hk
    simpa only [htail] using hv.2.1 k hk
  have hend : v (n + 1) ∈ ball x ((1 - 1 / (d : ℝ)) * r) := by
    simpa only [htail] using hv.2.2
  refine ⟨⟨?_, hend⟩, ?_⟩
  · intro k hk
    cases k with
    | zero => simpa [hv0] using hz
    | succ k => exact hbody k (by omega)
  · simpa only [A, Set.mem_ofPred_eq, add_sub_cancel] using hv.1.2

end Capacity
