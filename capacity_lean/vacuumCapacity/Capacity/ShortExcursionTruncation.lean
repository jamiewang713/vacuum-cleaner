import Capacity.ShortExcursionConcentration
import Capacity.EndpointAmplification

/-! Transfer the path envelope to the original increment law, and remove
large increments from the amplified endpoint event. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical

namespace Capacity

theorem iid_coordinate_bad_le {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ)
    {B : Set E} (hB : MeasurableSet B) :
    (Measure.pi (fun _ : Fin n => ν)) {x | ∃ i, x i ∈ B} ≤ n * ν B := by
  have heq : {x : Fin n → E | ∃ i, x i ∈ B} = ⋃ i : Fin n, {x | x i ∈ B} := by
    ext x; simp
  rw [heq]
  apply (measure_iUnion_fintype_le _ _).trans
  have heval (i : Fin n) : (Measure.pi (fun _ : Fin n => ν)) {x | x i ∈ B} = ν B := by
    change (Measure.pi (fun _ : Fin n => ν)) ((fun x => x i) ⁻¹' B) = ν B
    rw [← Measure.map_apply (measurable_pi_apply i) hB,
      (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq]
  simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem iid_map_event_le_add_disagreement {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {f : E → E} (hf : Measurable f)
    {n : ℕ} {A : Set (Fin n → E)} (hA : MeasurableSet A)
    (hdis : MeasurableSet {y | f y ≠ y}) :
    (Measure.pi (fun _ : Fin n => ν)) A ≤
      (Measure.pi (fun _ : Fin n => ν.map f)) A + n * ν {y | f y ≠ y} := by
  have : IsProbabilityMeasure (ν.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  let F : (Fin n → E) → (Fin n → E) := fun x i => f (x i)
  have hF : Measurable F := measurable_pi_lambda _ (fun i => hf.comp (measurable_pi_apply i))
  have hmap : (Measure.pi (fun _ : Fin n => ν)).map F =
      Measure.pi (fun _ : Fin n => ν.map f) :=
    Measure.pi_map_pi (fun _ => hf.aemeasurable)
  have hsub : A ⊆ F ⁻¹' A ∪ {x | ∃ i, f (x i) ≠ x i} := by
    intro x hx
    by_cases heq : F x = x
    · left; change F x ∈ A; rwa [heq]
    · right
      by_contra h
      apply heq
      funext i
      exact not_ne_iff.mp (fun hfi => h ⟨i, hfi⟩)
  have h := (measure_mono (μ := Measure.pi (fun _ : Fin n => ν)) hsub).trans (measure_union_le _ _)
  rw [← Measure.map_apply hF hA, hmap] at h
  exact h.trans (add_le_add le_rfl (iid_coordinate_bad_le ν n hdis))

theorem UnitPoissonCountLaw.reference_norm_failure_le
    {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) {ρ C : ℝ} (hρ : 0 ≤ ρ) (hρd : ρ ^ 2 ≤ d)
    (hC : 0 < C) (z : Space d) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) z n (shortNormFailure z C n) ≤
      ENNReal.ofReal ((n : ℝ) * 5 ^ d * Real.exp (-C * d / 8)) +
        n * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal)) := by
  have := hProcess.firstJumpLaw_probability
  have := hProcess.truncatedFirstJumpLaw_probability ρ
  have := iidReferencePathLaw_probability (truncatedFirstJumpLaw μ config ρ) z n
  let E := (finiteIncrementPath (n := n) z) ⁻¹' shortNormFailure z C n
  have hE : MeasurableSet E :=
    (measurableSet_shortNormFailure z C n).preimage (measurable_finiteIncrementPath z n)
  have h := iid_map_event_le_add_disagreement (poissonFirstJumpLaw μ config)
    (measurable_truncateJump ρ) hE
    ((measurableSet_eq_fun (measurable_truncateJump ρ) measurable_id).compl)
  have hp (ν : Measure (Space d)) [IsProbabilityMeasure ν] :
      iidReferencePathLaw ν z n (shortNormFailure z C n) =
        (Measure.pi (fun _ : Fin n => ν)) E := by
    rw [iidReferencePathLaw_eq_product_map, Measure.map_apply (measurable_finiteIncrementPath z n)
      (measurableSet_shortNormFailure z C n)]
  change _ ≤ (Measure.pi (fun _ : Fin n => truncatedFirstJumpLaw μ config ρ)) E + _ at h
  rw [← hp (poissonFirstJumpLaw μ config), ← hp (truncatedFirstJumpLaw μ config ρ)] at h
  apply h.trans
  apply add_le_add
  · apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact hProcess.truncated_reference_norm_failure_le hd hρ hρd hC z
  · exact mul_le_mul' le_rfl (hProcess.truncateJump_disagreement_le hd ρ)

theorem UnitPoissonCountLaw.shortEndpointMass_lower
    {d n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 4 ≤ d) {e : Space d} (he : ‖e‖ = 1)
    {a C K ρ : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (htime : (n : ℝ) ≤ a ^ 2)
    {L q m : ℕ} (hq : 0 < q) (hn : n = L * q + m)
    (hthreshold : (K + C) * a ≤
      (L : ℝ) * Real.sqrt ((q : ℝ) * (Real.exp (-1) * Real.log 2 / 16) / 2)) :
    ENNReal.ofReal (1 / 536 : ℝ) ^ L * ENNReal.ofReal (1 / 2 : ℝ) -
        n * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal)) ≤
      shortEndpointMass (poissonFirstJumpLaw μ config) e a C K ρ n := by
  have := hProcess.firstJumpLaw_probability
  let ν := poissonFirstJumpLaw μ config
  let κ := Measure.pi (fun _ : Fin n => ν)
  let E := {x : Fin n → Space d | (K + C) * a ≤ -⟪e, finitePartialSum x n⟫}
  let B := {x : Fin n → Space d | ∃ i, ρ ≤ ‖x i‖}
  have he' : ‖-e‖ = 1 := by simpa using he
  have hprob : ENNReal.ofReal (1 / 536 : ℝ) ^ L * ENNReal.ofReal (1 / 2 : ℝ) ≤ κ E := by
    have h := hProcess.iidSum_amplified_endpoint_lower hd he' hq L m
    rw [← hn] at h
    have hmap := congrArg (fun θ : Measure (Space d) => θ {y | (K + C) * a ≤ -⟪e, y⟫})
      (finitePartialSum_product_law (n := n) ν)
    rw [Measure.map_apply (measurable_finitePartialSum n n)
      (measurableSet_le measurable_const (by fun_prop))] at hmap
    rw [show κ E = iidSumLaw ν n {y | (K + C) * a ≤ -⟪e, y⟫} from hmap]
    exact h.trans (measure_mono (fun y hy => by
      change (K + C) * a ≤ -⟪e, y⟫
      simpa only [inner_neg_left] using hthreshold.trans hy))
  have hbad : κ B ≤ n * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal)) := by
    have h := iid_coordinate_bad_le ν n (measurableSet_le measurable_const (by fun_prop) :
      MeasurableSet {y : Space d | ρ ≤ ‖y‖})
    have ht : ν {y | ρ ≤ ‖y‖} =
        ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal)) := by
      simpa only [ν, Set.compl_ofPred, Metric.ball, dist_zero_right, not_lt] using
        hProcess.firstJumpLaw_tail (by omega) ρ
    rwa [ht] at h
  have hsub : E ⊆ boundedCyclicEndpoint (inwardAffineScore e a C) n (K * a) ρ ∪ B := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Or.inr hb
    · left
      refine ⟨?_, ?_⟩
      · intro i
        have hnxi : ‖x i‖ < ρ := lt_of_not_ge (fun h => hb ⟨i, h⟩)
        have hip := real_inner_le_norm (-e) (x i)
        rw [norm_neg, he, one_mul, inner_neg_left] at hip
        change -⟪e, x i⟫ - C / a ≤ ρ
        have := div_nonneg hC ha.le
        linarith
      · rw [finitePartialSum_inwardAffineScore e a C x le_rfl]
        have hmul := mul_le_mul_of_nonneg_right htime (div_nonneg hC ha.le)
        have hid : a ^ 2 * (C / a) = C * a := by field_simp
        rw [hid] at hmul
        change (K + C) * a ≤ -⟪e, finitePartialSum x n⟫ at hx
        linarith
  apply tsub_le_iff_right.mpr
  exact hprob.trans ((measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hbad)))

end Capacity
