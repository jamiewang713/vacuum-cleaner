import Capacity.CyclicPartialSums

/-! The cyclic rearrangement in Lemma 6.2 retains the entire terminal vector constraint. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Capacity.Paper62

theorem entrance_cyclic_initialization {d n : ℕ} (hn : 0 < n) (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (ell : Space d →L[ℝ] ℝ) {U : Set (Space d)} (mU : MeasurableSet U)
    (positive : ∀ x ∈ U, 0 ≤ ell x) :
    iidReferencePathLaw ν 0 n {v | v n ∈ U} / n ≤
      iidReferencePathLaw ν 0 n {v | v n ∈ U ∧ ∀ k ≤ n, 0 ≤ ell (v k)} := by
  have : NeZero n := ⟨hn.ne'⟩
  let W := finiteIncrementPath (d:=d) (n:=n) 0
  let P := Measure.pi (fun _ : Fin n => ν)
  let A := {v : Path d | v n ∈ U}
  let G := {v : Path d | v n ∈ U ∧ ∀ k ≤ n, 0 ≤ ell (v k)}
  have mA : MeasurableSet A := mU.preimage (measurable_pi_apply n)
  have mG : MeasurableSet G := by
    apply mA.inter
    change MeasurableSet {v : Path d | ∀ k ≤ n, 0 ≤ ell (v k)}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (ell.continuous.measurable.comp (measurable_pi_apply k))
  change iidReferencePathLaw ν 0 n A / n ≤ iidReferencePathLaw ν 0 n G
  rw [iidReferencePathLaw_eq_product_map,Measure.map_apply (measurable_finiteIncrementPath 0 n) mA,
    Measure.map_apply (measurable_finiteIncrementPath 0 n) mG]
  have incl : W ⁻¹' A ⊆ ⋃ j : Fin n, cyclicShift j ⁻¹' (W ⁻¹' G) := by
    intro x hx
    have endpoint : W x n ∈ U := hx
    have nonneg := positive _ endpoint
    rw [linear_finiteIncrementPath_zero] at nonneg
    obtain ⟨j,good⟩ := exists_cyclic_nonnegative_partial_sums _ nonneg
    apply mem_iUnion.mpr
    refine ⟨j,?_,?_⟩
    · change 0+finitePartialSum (cyclicShift j x) n ∈ U
      rwa [cyclicShift_total]
    · intro k hk
      rw [linear_finiteIncrementPath_zero]
      exact good k hk
  apply (ENNReal.div_le_iff (by exact_mod_cast hn.ne') (by simp)).mpr
  calc
    _ ≤ P (⋃ j : Fin n, cyclicShift j ⁻¹' (W ⁻¹' G)) := measure_mono incl
    _ ≤ ∑ j : Fin n, P (cyclicShift j ⁻¹' (W ⁻¹' G)) := measure_iUnion_fintype_le ..
    _ = ∑ _j : Fin n, P (W ⁻¹' G) := Finset.sum_congr rfl fun j _ =>
      (iid_cyclicShift_measurePreserving ν j).measure_preimage
        (mG.preimage (measurable_finiteIncrementPath 0 n)).nullMeasurableSet
    _ = _ := by simp [P,W,mul_comm]

end Capacity.Paper62

