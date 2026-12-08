import Capacity.BlockEndpointApproximation
import Capacity.KMTEndpointHypothesis

/-! Truncation of independent path endpoints preserves their product law.
Whole-block excursion failures are charged using the original path law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

def truncateVector {d : ℕ} (R : ℝ) (x : Space d) : Space d :=
  if ‖x‖ ≤ R then x else 0

theorem measurable_truncateVector {d : ℕ} (R : ℝ) :
    Measurable (truncateVector (d := d) R) :=
  measurable_id.ite (measurableSet_le measurable_norm measurable_const) measurable_const

theorem norm_truncateVector_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : Space d) :
    ‖truncateVector R x‖ ≤ R := by
  unfold truncateVector
  split_ifs with h
  · exact h
  · simpa using hR

def truncatedEndpoint {d : ℕ} (m : ℕ) (R : ℝ) (w : Path d) : Space d :=
  truncateVector R (w m)

theorem measurable_truncatedEndpoint {d : ℕ} (m : ℕ) (R : ℝ) :
    Measurable (truncatedEndpoint (d := d) m R) :=
  (measurable_truncateVector R).comp (measurable_pi_apply m)

def truncatedEndpointLaw {d : ℕ} (ν : Measure (Path d)) (m : ℕ) (R : ℝ) :
    Measure (Space d) := ν.map (truncatedEndpoint m R)

instance truncatedEndpointLaw_probability {d : ℕ} (ν : Measure (Path d))
    [IsProbabilityMeasure ν] (m : ℕ) (R : ℝ) :
    IsProbabilityMeasure (truncatedEndpointLaw ν m R) :=
  Measure.isProbabilityMeasure_map (measurable_truncatedEndpoint m R).aemeasurable

theorem truncatedEndpointLaw_bounded {d : ℕ} (ν : Measure (Path d))
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ y ∂truncatedEndpointLaw ν m R, ‖y‖ ≤ R := by
  apply (ae_map_iff (measurable_truncatedEndpoint m R).aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr
  exact Filter.Eventually.of_forall (fun w => norm_truncateVector_le hR (w m))

def iidPathBlocks {d : ℕ} (ν : Measure (Path d)) : Measure (ℕ → Path d) :=
  Measure.infinitePi (fun _ : ℕ => ν)

instance iidPathBlocks_probability {d : ℕ} (ν : Measure (Path d))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (iidPathBlocks ν) := by
  unfold iidPathBlocks
  infer_instance

def truncatedEndpoints {d : ℕ} (m : ℕ) (R : ℝ) (U : ℕ → Path d) : Path d :=
  fun i => truncatedEndpoint m R (U i)

theorem measurable_truncatedEndpoints {d : ℕ} (m : ℕ) (R : ℝ) :
    Measurable (truncatedEndpoints (d := d) m R) :=
  measurable_pi_lambda _ (fun i => (measurable_truncatedEndpoint m R).comp (measurable_pi_apply i))

theorem truncatedEndpoints_law {d : ℕ} (ν : Measure (Path d)) [IsProbabilityMeasure ν]
    (m : ℕ) (R : ℝ) :
    HasLaw (truncatedEndpoints m R)
      (Measure.infinitePi (fun _ : ℕ => truncatedEndpointLaw ν m R)) (iidPathBlocks ν) := by
  refine ⟨(measurable_truncatedEndpoints m R).aemeasurable, ?_⟩
  exact Measure.infinitePi_map_pi _ (fun _ => measurable_truncatedEndpoint m R)

def pathExcursion {d : ℕ} (m : ℕ) (R : ℝ) : Set (Path d) :=
  {w | ∃ s ≤ m, R < ‖w s‖}

theorem measurableSet_pathExcursion {d : ℕ} (m : ℕ) (R : ℝ) :
    MeasurableSet (pathExcursion (d := d) m R) := by
  unfold pathExcursion
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun s => (by simp : MeasurableSet {w : Path d | s ≤ m}).inter
    (measurableSet_lt measurable_const (measurable_pi_apply s).norm)

def blocksExcursion {d : ℕ} (K m : ℕ) (R : ℝ) : Set (ℕ → Path d) :=
  {U | ∃ i < K, U i ∈ pathExcursion m R}

theorem measurableSet_blocksExcursion {d : ℕ} (K m : ℕ) (R : ℝ) :
    MeasurableSet (blocksExcursion (d := d) K m R) := by
  unfold blocksExcursion
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun i => (by simp : MeasurableSet {U : ℕ → Path d | i < K}).inter
    ((measurableSet_pathExcursion m R).preimage (measurable_pi_apply i))

theorem iidPathBlocks_excursion_le {d : ℕ} (ν : Measure (Path d)) [IsProbabilityMeasure ν]
    (K m : ℕ) (R : ℝ) :
    iidPathBlocks ν (blocksExcursion K m R) ≤ (K : ℝ≥0∞) * ν (pathExcursion m R) := by
  have heq : blocksExcursion (d := d) K m R =
      ⋃ i ∈ Finset.range K, (fun U : ℕ → Path d => U i) ⁻¹' pathExcursion m R := by
    ext U
    simp [blocksExcursion]
  rw [heq]
  apply (measure_biUnion_finset_le _ _).trans
  have heval (i : ℕ) : iidPathBlocks ν ((fun U : ℕ → Path d => U i) ⁻¹' pathExcursion m R) =
      ν (pathExcursion m R) := by
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).hasLaw.measure_eq
      (measurableSet_pathExcursion m R)
  simp only [heval, Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl]

theorem iidPathBlocks_start_zero {d : ℕ} (ν : Measure (Path d)) [IsProbabilityMeasure ν]
    (hzero : ∀ᵐ w ∂ν, w 0 = 0) : ∀ᵐ U ∂iidPathBlocks ν, ∀ i, U i 0 = 0 := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).quasiMeasurePreserving.ae hzero

theorem noiseWindowLength_regular (m i : ℕ) :
    noiseWindowLength (fun j => j * m) i = m := by
  simp [noiseWindowLength, Nat.add_mul]

end Capacity
