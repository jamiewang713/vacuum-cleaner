import Capacity.MixedConvolutionConcentration
import Capacity.ReferenceVolumeConcentration
import Capacity.ShortExcursionIndependent

/-! Old-history avoidance after a random entrance. The entrance law can be a
subprobability dominated by a scalar multiple of volume. Every positive-time
visit is charged, including the first jump after entrance. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity

def mixedVolumeError (d : ℕ) (ρ : ℝ) (V : ℝ≥0∞) : ℝ≥0∞ :=
  (V * referenceVolumeError d ρ V) ^ (1 / 2 : ℝ)

theorem mixedVolumeError_mono (d : ℕ) (ρ : ℝ) : Monotone (mixedVolumeError d ρ) := by
  intro V W hVW
  exact ENNReal.rpow_le_rpow (mul_le_mul' hVW (referenceVolumeError_mono d ρ hVW)) (by norm_num)

theorem mixedVolumeError_le_linear {d : ℕ} (ρ : ℝ) {V : ℝ≥0∞} (hV : 1 ≤ V) :
    mixedVolumeError d ρ V ≤ V * mixedVolumeError d ρ 1 := by
  have he : referenceVolumeError d ρ V ≤ V * referenceVolumeError d ρ 1 := by
    unfold referenceVolumeError
    calc
      _ ≤ V * volume (ball (0 : Space d) (ρ / 2)) +
          (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ)) * V +
          V * (2 * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal))) := by
        exact add_le_add (add_le_add (le_mul_of_one_le_left' hV) le_rfl) (le_mul_of_one_le_left' hV)
      _ = _ := by ring
  unfold mixedVolumeError
  apply (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl he) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
  rw [← mul_assoc, ← pow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_natCast_mul]
  norm_num

theorem UnitPoissonCountLaw.mixed_firstJump_concentration
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (η : Measure (Space d)) [SFinite η] {m : ℝ≥0∞}
    (hη : η ≤ m • volume) (hmass : η univ ≤ m) {ρ : ℝ} (hρ : 0 < ρ)
    {F : Set (Space d)} (hF : MeasurableSet F) :
    (η ∗ poissonFirstJumpLaw μ config) F ≤ m * mixedVolumeError d ρ (volume F) := by
  have := hProcess.firstJumpLaw_probability
  have hsym : (poissonFirstJumpLaw μ config).map (fun x => -x) = poissonFirstJumpLaw μ config :=
    hProcess.firstJumpLaw_isometry hd (LinearIsometryEquiv.neg ℝ)
  have h := mixed_convolution_concentration η (poissonFirstJumpLaw μ config) hη hmass hsym
    (a := ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ))
    (b := volume (ball (0 : Space d) (ρ / 2)) +
      2 * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal)))
    (fun E hE => by
      have hb := two_step_concentration (poissonFirstJumpLaw μ config)
        (hProcess.firstJumpLaw_le_volume hd) hρ hE
      rw [hProcess.firstJumpLaw_tail hd ρ] at hb
      convert hb using 1; ac_rfl) hF
  simpa only [mixedVolumeError, referenceVolumeError, add_assoc, add_comm, add_left_comm] using h

theorem UnitPoissonCountLaw.mixed_iidSum_concentration
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (η : Measure (Space d)) [SFinite η] {m : ℝ≥0∞}
    (hη : η ≤ m • volume) (hmass : η univ ≤ m) {ρ : ℝ} (hρ : 0 < ρ)
    {k : ℕ} (hk : 1 ≤ k) {F : Set (Space d)} (hF : MeasurableSet F) :
    (η ∗ iidSumLaw (poissonFirstJumpLaw μ config) k) F ≤
      m * mixedVolumeError d ρ (volume F) := by
  have := hProcess.firstJumpLaw_probability
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := iidSumLaw_probability (poissonFirstJumpLaw μ config) j
  change (η ∗ (poissonFirstJumpLaw μ config ∗ iidSumLaw (poissonFirstJumpLaw μ config) j)) F ≤ _
  rw [← Measure.conv_assoc]
  exact convolution_preserves_target_volume_bound _ _ (fun V => m * mixedVolumeError d ρ V)
    (fun E hE => hProcess.mixed_firstJump_concentration hd η hη hmass hρ hE) hF

def shiftedFiniteVisit {d : ℕ} (F : Set (Space d)) (N : ℕ) : Set (Space d × Path d) :=
  {p | ∃ k, 1 ≤ k ∧ k ≤ N ∧ p.1 + p.2 k ∈ F}

theorem measurableSet_shiftedFiniteVisit {d : ℕ} {F : Set (Space d)}
    (hF : MeasurableSet F) (N : ℕ) : MeasurableSet (shiftedFiniteVisit F N) := by
  unfold shiftedFiniteVisit
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun k =>
    (by simp : MeasurableSet {p : Space d × Path d | 1 ≤ k}).inter
      ((by simp : MeasurableSet {p : Space d × Path d | k ≤ N}).inter (hF.preimage (by fun_prop)))

theorem shifted_reference_endpoint_law {d : ℕ} (η ν : Measure (Space d))
    [SFinite η] [IsProbabilityMeasure ν] {k N : ℕ} (hk : k ≤ N)
    {F : Set (Space d)} (hF : MeasurableSet F) :
    (η.prod (iidReferencePathLaw ν 0 N)) {p : Space d × Path d | p.1 + p.2 k ∈ F} =
      (η ∗ iidSumLaw ν k) F := by
  have := iidReferencePathLaw_probability ν (0 : Space d) N
  have heval : (iidReferencePathLaw ν 0 N).map (fun v => v k) = iidSumLaw ν k := by
    simpa only [sub_zero] using iidReferencePathLaw_centered_eval ν (0 : Space d) hk
  have hprod := Measure.map_prod_map η (iidReferencePathLaw ν 0 N)
    measurable_id (measurable_pi_apply k)
  rw [Measure.map_id, heval] at hprod
  rw [Measure.conv, hprod, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) hF]
  rfl

theorem UnitPoissonCountLaw.shifted_reference_visit_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (η : Measure (Space d)) [SFinite η] {m : ℝ≥0∞}
    (hη : η ≤ m • volume) (hmass : η univ ≤ m) {ρ : ℝ} (hρ : 0 < ρ)
    (N : ℕ) {F : Set (Space d)} (hF : MeasurableSet F) :
    (η.prod (iidReferencePathLaw (poissonFirstJumpLaw μ config) 0 N)) (shiftedFiniteVisit F N) ≤
      (N : ℝ≥0∞) * (m * mixedVolumeError d ρ (volume F)) := by
  have := hProcess.firstJumpLaw_probability
  let ν := η.prod (iidReferencePathLaw (poissonFirstJumpLaw μ config) 0 N)
  have heq : shiftedFiniteVisit F N =
      ⋃ k ∈ Finset.Icc 1 N, {p : Space d × Path d | p.1 + p.2 k ∈ F} := by
    ext p
    simp only [shiftedFiniteVisit, mem_ofPred_eq, mem_iUnion, Finset.mem_Icc]
    aesop
  rw [heq]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 N, ν {p : Space d × Path d | p.1 + p.2 k ∈ F} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 N, m * mixedVolumeError d ρ (volume F) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [show ν {p : Space d × Path d | p.1 + p.2 k ∈ F} =
        (η ∗ iidSumLaw (poissonFirstJumpLaw μ config) k) F from
          shifted_reference_endpoint_law _ _ (Finset.mem_Icc.mp hk).2 hF]
      exact hProcess.mixed_iidSum_concentration hd η hη hmass hρ (Finset.mem_Icc.mp hk).1 hF
    _ = _ := by simp [Nat.card_Icc]

theorem UnitPoissonCountLaw.shifted_fresh_visit_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (η : Measure (Space d)) [SFinite η] {m : ℝ≥0∞}
    (hη : η ≤ m • volume) (hmass : η univ ≤ m) {ρ : ℝ} (hρ : 0 < ρ)
    (N : ℕ) {F : Set (Space d)} (hF : MeasurableSet F) :
    (η.prod (poissonGreedyLaw μ config 0)) (shiftedFiniteVisit F N) ≤
      m * ((N : ℝ≥0∞) * mixedVolumeError d ρ (volume F) + finiteComparisonError d N ρ) := by
  have := hProcess.firstJumpLaw_probability
  have := hProcess.greedyLaw_isProbabilityMeasure (0 : Space d)
  have := iidReferencePathLaw_probability (poissonFirstJumpLaw μ config) (0 : Space d) N
  have hE := measurableSet_shiftedFiniteVisit hF N
  have hf (z : Space d) := hProcess.finite_event_le_reference_add_error hd (0 : Space d) N hρ
    (hE.preimage (measurable_const.prodMk measurable_id))
    (show ∀ v : Path d, (z, freezePath N v) ∈ shiftedFiniteVisit F N ↔
      (z, v) ∈ shiftedFiniteVisit F N from by
      intro v
      constructor <;> rintro ⟨k, hk, hkN, h⟩ <;> refine ⟨k, hk, hkN, ?_⟩ <;>
        simpa only [freezePath, min_eq_left hkN] using h)
  have hcompare : (η.prod (poissonGreedyLaw μ config 0)) (shiftedFiniteVisit F N) ≤
      (η.prod (iidReferencePathLaw (poissonFirstJumpLaw μ config) 0 N)) (shiftedFiniteVisit F N) +
        m * finiteComparisonError d N ρ := by
    rw [Measure.prod_apply hE, Measure.prod_apply hE]
    apply (lintegral_mono hf).trans
    simp only [id_eq]
    have hm : Measurable (fun z : Space d =>
        (iidReferencePathLaw (poissonFirstJumpLaw μ config) 0 N) (Prod.mk z ⁻¹' shiftedFiniteVisit F N)) :=
      measurable_measure_prodMk_left hE
    rw [lintegral_add_left hm, lintegral_const]
    exact add_le_add le_rfl (by simpa only [mul_comm] using mul_le_mul' hmass (le_refl (finiteComparisonError d N ρ)))
  apply hcompare.trans
  have href := hProcess.shifted_reference_visit_le hd η hη hmass hρ N hF
  apply (add_le_add href le_rfl).trans_eq
  ring

end Capacity
