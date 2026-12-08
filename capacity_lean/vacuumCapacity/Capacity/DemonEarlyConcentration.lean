import Capacity.ReferenceVolumeConcentration
import Capacity.FinitePoissonExit

/-! Short-time history avoidance with two different spatial scales. Only
the one-step neighborhood pays its full swept volume. Later visits pay the
proved two-step concentration coefficient times a larger local volume. One
finite-coupling bad event pays both comparison failure and the jump cap. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

theorem freezePath_mem_finiteVisit_iff {d : ℕ} (F : Set (Space d)) (N : ℕ) (v : Path d) :
    freezePath N v ∈ finiteVisit F N ↔ v ∈ finiteVisit F N := by
  constructor <;> rintro ⟨i, hi, h⟩ <;> refine ⟨i, hi, ?_⟩ <;>
    simpa only [freezePath, min_eq_left (show i + 1 ≤ N by have := Finset.mem_range.mp hi; omega)] using h

theorem UnitPoissonCountLaw.finite_visit_le_concentration
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d)
    {N : ℕ} (hN : 0 < N) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    {F : Set (Space d)} (hF : MeasurableSet F) :
    poissonGreedyLaw μ config start (finiteVisit F N) ≤
      volume (ball start ρ ∩ F) + (N - 1 : ℕ) *
        referenceVolumeError d η (volume (ball start ((N : ℝ) * ρ) ∩ F)) +
        finiteComparisonError d N ρ := by
  obtain ⟨γ, _, ha, hr, he⟩ := hProcess.exists_finite_reference_coupling hd start N hρ
  let A : Set (Path d × Path d) := Prod.fst ⁻¹' finiteVisit F N
  let F₁ := ball start ρ ∩ F
  let F₂ := ball start ((N : ℝ) * ρ) ∩ F
  let B₁ : Set (Path d × Path d) := {p | p.2 1 ∈ F₁}
  let B₂ : Set (Path d × Path d) := Prod.snd ⁻¹' referenceLaterVisit F₂ N
  have hF₁ : MeasurableSet F₁ := isOpen_ball.measurableSet.inter hF
  have hF₂ : MeasurableSet F₂ := isOpen_ball.measurableSet.inter hF
  have hstart : ∀ᵐ p ∂γ, p.1 0 = start := by
    apply (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mp
    rw [ha]
    apply (ae_map_iff (measurable_freezePath N).aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mpr
    simpa only [freezePath, zero_min] using hProcess.greedyLaw_starts_ae start
  have hmass : γ A = poissonGreedyLaw μ config start (finiteVisit F N) := by
    rw [← Measure.map_apply measurable_fst (measurableSet_finiteVisit hF N), ha,
      Measure.map_apply (measurable_freezePath N) (measurableSet_finiteVisit hF N)]
    congr 1
    ext v
    exact freezePath_mem_finiteVisit_iff F N v
  have hfirst : γ B₁ =
      iidReferencePathLaw (poissonFirstJumpLaw μ config) start N {v | v 1 ∈ F₁} := by
    have htest : MeasurableSet {v : Path d | v 1 ∈ F₁} :=
      hF₁.preimage (measurable_pi_apply 1)
    rw [← hr, Measure.map_apply measurable_snd htest]
    rfl
  have hlater : γ B₂ =
      iidReferencePathLaw (poissonFirstJumpLaw μ config) start N (referenceLaterVisit F₂ N) := by
    rw [← hr, Measure.map_apply measurable_snd (measurableSet_referenceLaterVisit hF₂ N)]
  have hsub : ∀ᵐ p ∂γ, p ∈ A → p ∈ (B₁ ∪ B₂) ∪ comparisonBad N ρ := by
    filter_upwards [hstart] with p hp
    rintro ⟨i, hi, hmem⟩
    by_cases hbad : p ∈ comparisonBad N ρ
    · exact Or.inr hbad
    left
    have hkN : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
    have hagree : ∀ k ≤ N, p.1 k = p.2 k :=
      fun k hk => not_not.mp (fun h => hbad (Or.inl ⟨k, hk, h⟩))
    have hcap : ∀ j < N, dist (p.1 j) (p.1 (j + 1)) < ρ :=
      fun j hj => lt_of_not_ge (fun h => hbad (Or.inr ⟨j, hj, h⟩))
    by_cases hi0 : i = 0
    · left
      subst i
      change p.2 1 ∈ ball start ρ ∩ F
      rw [← hagree 1 hN]
      exact ⟨by simpa only [mem_ball, hp, zero_add, dist_comm] using hcap 0 hN, hmem⟩
    · right
      refine ⟨i + 1, by omega, hkN, ?_⟩
      change p.2 (i + 1) ∈ ball start ((N : ℝ) * ρ) ∩ F
      rw [← hagree (i + 1) hkN]
      refine ⟨?_, hmem⟩
      have hdist := path_dist_lt_of_strict_step_cap p.1 (N := N) (k := i + 1)
        hρ (by omega) hkN hcap
      simpa only [mem_ball, hp] using hdist
  calc
    _ = γ A := hmass.symm
    _ ≤ γ ((B₁ ∪ B₂) ∪ comparisonBad N ρ) := measure_mono_ae hsub
    _ ≤ (γ B₁ + γ B₂) + γ (comparisonBad N ρ) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := by
      rw [hfirst, hlater]
      exact add_le_add (add_le_add
        (hProcess.reference_endpoint_le_volume hd start (by omega) hN hF₁)
        (hProcess.reference_later_visit_volume_le hd start N hη hF₂)) he

theorem UnitPoissonCountLaw.demon_history_hit_eq_visit
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (r : Demon.Record d) (n N : ℕ) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n N} =
      poissonGreedyLaw μ config (r.2 n) (finiteVisit (closure (Demon.history r n)) N) := by
  have heq : {w : Path d | (r, w) ∈ Demon.historyHitTest n N} =
      {w | (fun k => r.2 n + w k) ∈ finiteVisit (closure (Demon.history r n)) N} := by
    ext w
    constructor
    · rintro ⟨k, hk, hkN, hmem⟩
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      simpa only [show k - 1 + 1 = k by omega] using hmem
    · rintro ⟨i, hi, hmem⟩
      exact ⟨i + 1, by omega, by have := Finset.mem_range.mp hi; omega, hmem⟩
  rw [heq]
  exact hProcess.shifted_origin_event (r.2 n) (measurableSet_finiteVisit isClosed_closure.measurableSet N)

theorem UnitPoissonCountLaw.demon_early_history_concentration_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (r : Demon.Record d) (n : ℕ)
    {N : ℕ} (hN : 0 < N) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n N} ≤
      volume (ball (r.2 n) ρ ∩ closure (Demon.history r n)) + (N - 1 : ℕ) *
        referenceVolumeError d η (volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (Demon.history r n))) +
        finiteComparisonError d N ρ := by
  rw [hProcess.demon_history_hit_eq_visit r n N]
  exact hProcess.finite_visit_le_concentration hd (r.2 n) hN hρ hη isClosed_closure.measurableSet

end Capacity
