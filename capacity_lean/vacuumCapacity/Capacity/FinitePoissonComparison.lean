import Capacity.FiniteComparisonError

/-! Original-model finite comparison and transfer of arbitrary measurable
prefix events, including the annular entrance event. No conditional law or
quantitative coupling estimate is assumed. The error grows quadratically in
the finite horizon and does not prove the long-time concatenation target. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem UnitPoissonCountLaw.poissonFirstJumpLaw_completion
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) :
    poissonFirstJumpLaw μ.completion (fun ω : NullMeasurableSpace Ω μ => config ω) =
      poissonFirstJumpLaw μ config := by
  apply Measure.ext
  intro B hB
  have hc : Measurable (fun ω : NullMeasurableSpace Ω μ =>
      greedyPath (config ω).1 0 1) :=
    @measurable_greedyPath_eval d Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ)))
      config hProcess.configuration_measurable_completion (fun _ => 0) measurable_const 1
  have ha : AEMeasurable (fun ω => greedyPath (config ω).1 0 1) μ :=
    (measurable_pi_apply 1).comp_aemeasurable (hProcess.greedyPath_aemeasurable 0)
  change (μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
    greedyPath (config ω).1 0 1)) B = (μ.map (fun ω => greedyPath (config ω).1 0 1)) B
  rw [Measure.map_apply hc hB, Measure.map_apply_of_aemeasurable ha hB]
  rfl

theorem UnitPoissonCountLaw.completed_prefix_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (start : Space d) (n : ℕ) :
    μ.completion.map (fun ω : NullMeasurableSpace Ω μ => greedyPrefix start n (config ω)) =
      (poissonGreedyLaw μ config start).map (freezePath n) := by
  have hp : Measurable (fun ω : NullMeasurableSpace Ω μ =>
      greedyPath (config ω).1 start) :=
    @measurable_greedyPath d Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ)))
      config hProcess.configuration_measurable_completion (fun _ => start) measurable_const
  have heq : (poissonGreedyLaw μ.completion
      (fun ω : NullMeasurableSpace Ω μ => config ω) start).map (freezePath n) =
      μ.completion.map (fun ω : NullMeasurableSpace Ω μ => greedyPrefix start n (config ω)) := by
    rw [poissonGreedyLaw, Measure.map_map (measurable_freezePath n) hp]
    rfl
  rw [← heq, hProcess.poissonGreedyLaw_completion]

/-- A complete finite coupling with both correct marginals and an explicit
unconditional error bound, from the defining Poisson count laws and d>0.
There is no additional measurability, history-cap, relaxation or access premise. -/
theorem UnitPoissonCountLaw.exists_finite_reference_coupling
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ γ : Measure (Path d × Path d), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = (poissonGreedyLaw μ config start).map (freezePath n) ∧
      γ.map Prod.snd = iidReferencePathLaw (poissonFirstJumpLaw μ config) start n ∧
      γ (comparisonBad n ρ) ≤ finiteComparisonError d n ρ := by
  have : IsProbabilityMeasure μ.completion := hProcess.completion.isProbabilityMeasure
  let γ := finiteComparisonLaw μ.completion
    (fun ω : NullMeasurableSpace Ω μ => config ω) start n
  have hp : IsProbabilityMeasure γ := finiteComparisonLaw_probability μ.completion
    hProcess.configuration_measurable_completion start n
  have ha := hProcess.completion.finiteComparisonLaw_actual_law
    hProcess.configuration_measurable_completion hd start n
  have hr := hProcess.completion.finiteComparisonLaw_reference_law
    hProcess.configuration_measurable_completion start n
  have he := hProcess.completion.finiteComparisonLaw_bad_le
    hProcess.configuration_measurable_completion hd start n hρ
  rw [hProcess.completed_prefix_law start n] at ha
  rw [hProcess.poissonFirstJumpLaw_completion] at hr
  exact ⟨γ, hp, ha, hr, he⟩

/-- Every measurable event determined by the first n steps transfers at this
explicit error. In particular, no positive clearance of the obstacle is needed. -/
theorem UnitPoissonCountLaw.prefix_event_reference_lower
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {S : Set (Path d)} (hS : MeasurableSet S)
    (hprefix : ∀ v, freezePath n v ∈ S ↔ v ∈ S) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) start n S - finiteComparisonError d n ρ ≤
      poissonGreedyLaw μ config start S := by
  obtain ⟨γ, hprob, ha, hr, he⟩ := hProcess.exists_finite_reference_coupling hd start n hρ
  let A : Set (Path d × Path d) := {p | p.2 ∈ S}
  let B : Set (Path d × Path d) := {p | p.1 ∈ S}
  have hA : γ A = iidReferencePathLaw (poissonFirstJumpLaw μ config) start n S := by
    rw [← hr, Measure.map_apply measurable_snd hS]
    rfl
  have hB : γ B = poissonGreedyLaw μ config start S := by
    change γ (Prod.fst ⁻¹' S) = _
    rw [← Measure.map_apply measurable_fst hS, ha,
      Measure.map_apply (measurable_freezePath n) hS]
    congr 1
    ext v
    exact hprefix v
  have hsub : A ⊆ B ∪ comparisonBad n ρ := by
    intro p hp
    by_cases hb : p ∈ comparisonBad n ρ
    · exact Or.inr hb
    · left
      have hagree : ∀ k ≤ n, p.1 k = p.2 k :=
        fun k hk => not_not.mp (fun h => hb (Or.inl ⟨k, hk, h⟩))
      have hfrozen : freezePath n p.1 = freezePath n p.2 := by
        funext k
        exact hagree (min k n) (min_le_right _ _)
      exact (hprefix p.1).mp (hfrozen ▸ (hprefix p.2).mpr hp)
  apply tsub_le_iff_right.mpr
  rw [← hA]
  exact (measure_mono hsub).trans ((measure_union_le B _).trans
    (by rw [hB]; exact add_le_add le_rfl he))

/-- The original-model entrance probability is bounded below by the iid
reference entrance probability minus the fully accounted finite coupling error.
The reference entrance probability itself remains a separate proof obligation. -/
theorem UnitPoissonCountLaw.annular_rung_reference_lower
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (L depth : ℝ) {F : Set (Space d)} (hF : MeasurableSet F) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) start n (annularRung L F n depth) -
        finiteComparisonError d n ρ ≤ poissonGreedyLaw μ config start (annularRung L F n depth) :=
  hProcess.prefix_event_reference_lower hd start n hρ
    (measurableSet_annularRung L hF n depth) (freezePath_mem_annularRung_iff L F n depth)

end Capacity
