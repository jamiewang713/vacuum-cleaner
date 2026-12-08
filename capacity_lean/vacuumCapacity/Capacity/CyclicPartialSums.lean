import Capacity.FiniteIncrementPath
import Mathlib.Algebra.Group.Fin.Basic

/-! The cyclic-rotation lower bound for the initial entrance block. The
deterministic minimum-partial-sum argument and invariance of the finite iid
product law are both proved. No cyclic-invariance assumption is introduced. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical Fin.NatCast

namespace Capacity

theorem periodic_sum_has_nonnegative_shift (f : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hperiod : ∀ k, f (n + k) = f k) (htotal : 0 ≤ ∑ i ∈ Finset.range n, f i) :
    ∃ j < n, ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, f (j + i) := by
  let S := fun k => ∑ i ∈ Finset.range k, f i
  obtain ⟨j, hj, hmin⟩ := (Finset.range n).exists_min_image S ⟨0, by simpa using hn⟩
  have hjn : j < n := Finset.mem_range.mp hj
  have hzero : S j ≤ 0 := by simpa [S] using hmin 0 (by simpa using hn)
  have hmin' (r : ℕ) (hr : r ≤ n) : S j ≤ S r := by
    by_cases hrn : r < n
    · exact hmin r (Finset.mem_range.mpr hrn)
    · have heq : r = n := by omega
      subst r
      exact hzero.trans htotal
  have hperiodSum (r : ℕ) : S (n + r) = S n + S r := by
    dsimp [S]
    rw [Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hperiod i)
  refine ⟨j, hjn, ?_⟩
  intro k hk
  have hsplit : S (j + k) = S j + ∑ i ∈ Finset.range k, f (j + i) :=
    Finset.sum_range_add f j k
  have hSj : S j ≤ S (j + k) := by
    by_cases hwrap : j + k ≤ n
    · exact hmin' (j + k) hwrap
    · have hremain : j + k - n ≤ n := by omega
      have heq : j + k = n + (j + k - n) := by omega
      rw [heq, hperiodSum]
      have hlast := hmin' (j + k - n) hremain
      change 0 ≤ S n at htotal
      linarith
  linarith

def cyclicShift {E : Type*} {n : ℕ} (j : Fin n) (x : Fin n → E) : Fin n → E :=
  fun i => x (i + j)

theorem finitePartialSum_eq_range {E : Type*} [AddCommMonoid E] {n : ℕ} [NeZero n]
    (x : Fin n → E) {k : ℕ} (hk : k ≤ n) :
    finitePartialSum x k = ∑ i ∈ Finset.range k, x (↑i : Fin n) := by
  have hsum := Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < k then x (↑i : Fin n) else 0) n
  simp only [Fin.cast_val_eq_self] at hsum
  rw [finitePartialSum, hsum, ← Finset.sum_filter]
  have heq : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [heq]

theorem exists_cyclic_nonnegative_partial_sums {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (htotal : 0 ≤ finitePartialSum x n) :
    ∃ j : Fin n, ∀ k ≤ n, 0 ≤ finitePartialSum (cyclicShift j x) k := by
  rw [finitePartialSum_eq_range x le_rfl] at htotal
  obtain ⟨j, hj, hgood⟩ := periodic_sum_has_nonnegative_shift
    (fun i => x (↑i : Fin n)) (NeZero.pos n)
    (fun k => by simp [Nat.cast_add]) htotal
  refine ⟨⟨j, hj⟩, ?_⟩
  intro k hk
  rw [finitePartialSum_eq_range _ hk]
  convert hgood k hk using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [cyclicShift, Nat.cast_add, Fin.natCast_eq_mk hj, add_comm]

theorem cyclicShift_total {E : Type*} [AddCommMonoid E] {n : ℕ} [NeZero n]
    (j : Fin n) (x : Fin n → E) :
    finitePartialSum (cyclicShift j x) n = finitePartialSum x n := by
  rw [finitePartialSum_eq_sum _ le_rfl, finitePartialSum_eq_sum _ le_rfl]
  exact Equiv.sum_comp (Equiv.addRight j) x

theorem iid_cyclicShift_measurePreserving {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {n : ℕ} [NeZero n] (j : Fin n) :
    MeasurePreserving (cyclicShift (E := E) j)
      (Measure.pi (fun _ : Fin n => ν)) (Measure.pi (fun _ : Fin n => ν)) := by
  have h := MeasurePreserving.symm
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => E) (Equiv.addRight j))
    (measurePreserving_piCongrLeft (α := fun _ : Fin n => E)
      (fun _ : Fin n => ν) (Equiv.addRight j))
  convert h using 1
  rfl

def cyclicGood {E : Type*} (f : E → ℝ) (n : ℕ) (b : ℝ) : Set (Fin n → E) :=
  {x | (∀ k ≤ n, 0 ≤ finitePartialSum (fun i => f (x i)) k) ∧
    b ≤ finitePartialSum (fun i => f (x i)) n}

theorem measurableSet_cyclicGood {E : Type*} [MeasurableSpace E] {f : E → ℝ}
    (hf : Measurable f) (n : ℕ) (b : ℝ) : MeasurableSet (cyclicGood f n b) := by
  have hp (k : ℕ) : Measurable (fun x : Fin n → E => finitePartialSum (fun i => f (x i)) k) :=
    (measurable_finitePartialSum n k).comp
      (measurable_pi_lambda _ (fun i => hf.comp (measurable_pi_apply i)))
  unfold cyclicGood
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun k : ℕ => MeasurableSet.iInter fun _ : k ≤ n =>
    measurableSet_le measurable_const (hp k)).inter (measurableSet_le measurable_const (hp n))

/-- At probability cost at most n, an iid sequence with a nonnegative
terminal score can be rotated to keep every partial score nonnegative. -/
theorem iid_cyclic_partial_sum_lower {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {f : E → ℝ} (hf : Measurable f)
    {n : ℕ} [NeZero n] {b : ℝ} (hb : 0 ≤ b) :
    (Measure.pi (fun _ : Fin n => ν))
        {x | b ≤ finitePartialSum (fun i => f (x i)) n} / n ≤
      (Measure.pi (fun _ : Fin n => ν)) (cyclicGood f n b) := by
  let νn := Measure.pi (fun _ : Fin n => ν)
  have hsub : {x : Fin n → E | b ≤ finitePartialSum (fun i => f (x i)) n} ⊆
      ⋃ j : Fin n, (cyclicShift j) ⁻¹' cyclicGood f n b := by
    intro x hx
    obtain ⟨j, hj⟩ := exists_cyclic_nonnegative_partial_sums (fun i => f (x i)) (hb.trans hx)
    refine mem_iUnion.mpr ⟨j, hj, ?_⟩
    change b ≤ finitePartialSum (cyclicShift j (fun i => f (x i))) n
    rw [cyclicShift_total]
    exact hx
  apply (ENNReal.div_le_iff (by exact_mod_cast (NeZero.ne n)) (by simp)).mpr
  calc
    _ ≤ νn (⋃ j : Fin n, (cyclicShift j) ⁻¹' cyclicGood f n b) := measure_mono hsub
    _ ≤ ∑ j : Fin n, νn ((cyclicShift j) ⁻¹' cyclicGood f n b) := measure_iUnion_fintype_le _ _
    _ = ∑ _j : Fin n, νn (cyclicGood f n b) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (iid_cyclicShift_measurePreserving ν j).measure_preimage
        (measurableSet_cyclicGood hf n b).nullMeasurableSet
    _ = _ := by simp [νn, mul_comm]

/-- The path event used for the remaining N-1 inward increments of the seed. -/
def inwardPartialSumEvent {d : ℕ} (ell : Space d →L[ℝ] ℝ) (n : ℕ) (b : ℝ) :
    Set (Path d) :=
  {v | (∀ k ≤ n, 0 ≤ ell (v k)) ∧ b ≤ ell (v n)}

theorem measurableSet_inwardPartialSumEvent {d : ℕ} (ell : Space d →L[ℝ] ℝ)
    (n : ℕ) (b : ℝ) : MeasurableSet (inwardPartialSumEvent ell n b) := by
  have hp (k : ℕ) : Measurable (fun v : Path d => ell (v k)) :=
    ell.continuous.measurable.comp (measurable_pi_apply k)
  unfold inwardPartialSumEvent
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun k : ℕ => MeasurableSet.iInter fun _ : k ≤ n =>
    measurableSet_le measurable_const (hp k)).inter (measurableSet_le measurable_const (hp n))

theorem linear_finiteIncrementPath_zero {d n : ℕ} (ell : Space d →L[ℝ] ℝ)
    (x : Fin n → Space d) (k : ℕ) :
    ell (finiteIncrementPath 0 x k) = finitePartialSum (fun i => ell (x i)) k := by
  simp only [finiteIncrementPath, finitePartialSum, zero_add, map_sum, apply_ite, map_zero]

/-- The cyclic lower bound for the actual reference-path law used in the
Poisson coupling. The endpoint lower tail is not assumed or replaced by an
axiom: its actual probability appears on the left and is still to be bounded
using the Poisson increment's moments. -/
theorem iidReferencePathLaw_inward_lower {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (ell : Space d →L[ℝ] ℝ) {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 ≤ b) :
    iidReferencePathLaw ν 0 n {v | b ≤ ell (v n)} / n ≤
      iidReferencePathLaw ν 0 n (inwardPartialSumEvent ell n b) := by
  have : NeZero n := ⟨by omega⟩
  have hterminal : MeasurableSet {v : Path d | b ≤ ell (v n)} :=
    measurableSet_le measurable_const
      (ell.continuous.measurable.comp (measurable_pi_apply n))
  rw [iidReferencePathLaw_eq_product_map,
    Measure.map_apply (measurable_finiteIncrementPath 0 n) hterminal,
    Measure.map_apply (measurable_finiteIncrementPath 0 n)
      (measurableSet_inwardPartialSumEvent ell n b)]
  simpa only [Set.preimage_ofPred_eq, inwardPartialSumEvent, cyclicGood,
    linear_finiteIncrementPath_zero] using
      (iid_cyclic_partial_sum_lower ν ell.continuous.measurable (n := n) hb)

/-- Original-model specialization; no rotation-invariance or endpoint-tail
premise is added to the defining Poisson count laws. -/
theorem UnitPoissonCountLaw.reference_inward_lower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (ell : Space d →L[ℝ] ℝ)
    {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) 0 n {v | b ≤ ell (v n)} / n ≤
      iidReferencePathLaw (poissonFirstJumpLaw μ config) 0 n (inwardPartialSumEvent ell n b) := by
  have := hProcess.firstJumpLaw_probability
  exact iidReferencePathLaw_inward_lower (poissonFirstJumpLaw μ config) ell hn hb

/-- Combining the independently constrained first jump with the cyclic event
on all remaining jumps. Both factors retain their actual probabilities;
the numerical first-jump and moment bounds are separate obligations. -/
theorem iidReferencePathLaw_first_inward_lower {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (start : Space d) (ell : Space d →L[ℝ] ℝ)
    {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    {A : Set (Space d)} (hA : MeasurableSet A) :
    ν A * (iidReferencePathLaw ν 0 n {v | b ≤ ell (v n)} / n) ≤
      iidReferencePathLaw ν start (n + 1)
        {v | v 1 - start ∈ A ∧ referenceAfterFirst v ∈ inwardPartialSumEvent ell n b} := by
  have := iidReferencePathLaw_probability ν (0 : Space d) n
  have hread : Measurable (fun v : Path d => (v 1 - start, referenceAfterFirst v)) :=
    ((measurable_pi_apply 1).sub measurable_const).prodMk measurable_referenceAfterFirst
  have hlaw := congrArg (fun θ : Measure (Space d × Path d) =>
      θ (A ×ˢ inwardPartialSumEvent ell n b)) (iidReferencePathLaw_first_tail ν start n)
  rw [Measure.map_apply hread (hA.prod (measurableSet_inwardPartialSumEvent ell n b)),
    Measure.prod_prod] at hlaw
  change ν A * (_ / _) ≤ iidReferencePathLaw ν start (n + 1)
    ((fun v => (v 1 - start, referenceAfterFirst v)) ⁻¹' (A ×ˢ inwardPartialSumEvent ell n b))
  rw [hlaw]
  exact mul_le_mul' le_rfl (iidReferencePathLaw_inward_lower ν ell hn hb)

end Capacity
