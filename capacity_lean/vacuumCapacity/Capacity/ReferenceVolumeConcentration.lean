import Capacity.ReferencePathConcentration

/-! The finite iid reference walk has an affine small-set bound at every
time from two onward. Keeping the target-volume factor explicit permits
large but sufficiently sparse pieces of the old history. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

def referenceVolumeError (d : ℕ) (ρ : ℝ) (V : ℝ≥0∞) : ℝ≥0∞ :=
  volume (ball (0 : Space d) (ρ / 2)) +
    (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ)) * V +
      2 * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal))

theorem referenceVolumeError_mono (d : ℕ) (ρ : ℝ) : Monotone (referenceVolumeError d ρ) := by
  intro V W hVW
  exact add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hVW)) le_rfl

theorem iidSumLaw_succ_le_volume {d : ℕ} (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (hν : ν ≤ volume) (k : ℕ) : iidSumLaw ν (k + 1) ≤ volume := by
  have := iidSumLaw_probability ν k
  exact convolution_le_volume ν (iidSumLaw ν k) hν

theorem UnitPoissonCountLaw.reference_endpoint_le_volume
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {F : Set (Space d)} (hF : MeasurableSet F) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) start n {v | v k ∈ F} ≤ volume F := by
  have := hProcess.firstJumpLaw_probability
  let A := (fun x : Space d => x + start) ⁻¹' F
  have hA : MeasurableSet A := hF.preimage (by fun_prop)
  have heq : {v : Path d | v k ∈ F} = (fun v => v k - start) ⁻¹' A := by
    ext v
    simp [A]
  have heval : Measurable (fun v : Path d => v k - start) := by fun_prop
  rw [heq, ← Measure.map_apply heval hA, iidReferencePathLaw_centered_eval _ start hkn]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact (Measure.le_iff'.mp (iidSumLaw_succ_le_volume _ (hProcess.firstJumpLaw_le_volume hd) j) A).trans_eq
    (measure_preimage_add_right volume start F)

theorem UnitPoissonCountLaw.reference_endpoint_volume_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {F : Set (Space d)} (hF : MeasurableSet F) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) start n {v | v k ∈ F} ≤
      referenceVolumeError d ρ (volume F) := by
  have := hProcess.firstJumpLaw_probability
  let A := (fun x : Space d => x + start) ⁻¹' F
  have hA : MeasurableSet A := hF.preimage (by fun_prop)
  have heq : {v : Path d | v k ∈ F} = (fun v => v k - start) ⁻¹' A := by
    ext v
    simp [A]
  have heval : Measurable (fun v : Path d => v k - start) := by fun_prop
  rw [heq, ← Measure.map_apply heval hA, iidReferencePathLaw_centered_eval _ start hkn]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h := iid_sum_concentration (poissonFirstJumpLaw μ config)
    (hProcess.firstJumpLaw_le_volume hd) j hρ hA
  rw [hProcess.firstJumpLaw_tail hd ρ, measure_preimage_add_right volume start F] at h
  exact h

theorem UnitPoissonCountLaw.reference_later_visit_volume_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {F : Set (Space d)} (hF : MeasurableSet F) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) start n (referenceLaterVisit F n) ≤
      (n - 1 : ℕ) * referenceVolumeError d ρ (volume F) := by
  have heq : referenceLaterVisit F n = ⋃ k ∈ Finset.Icc 2 n, {v : Path d | v k ∈ F} := by
    ext v
    simp only [referenceLaterVisit, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_Icc]
    aesop
  rw [heq]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 2 n,
        iidReferencePathLaw (poissonFirstJumpLaw μ config) start n {v | v k ∈ F} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 2 n, referenceVolumeError d ρ (volume F) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hProcess.reference_endpoint_volume_bound hd start
        (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hρ hF
    _ = _ := by simp [Nat.card_Icc]

end Capacity
