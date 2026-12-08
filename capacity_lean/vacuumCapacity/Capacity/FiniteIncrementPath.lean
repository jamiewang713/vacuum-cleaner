import Capacity.ReferencePathConcentration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! A finite product realization of the reference path in the Poisson
comparison. This identifies its entire path law, not just its endpoint.
It allows permutations of the independent increments to be used without
assuming any extra exchangeability property of the cleaner. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity

def finitePartialSum {E : Type*} [AddCommMonoid E] {n : ℕ}
    (x : Fin n → E) (k : ℕ) : E :=
  ∑ i : Fin n, if (i : ℕ) < k then x i else 0

theorem finitePartialSum_eq_sum {E : Type*} [AddCommMonoid E] {n k : ℕ}
    (x : Fin n → E) (hk : n ≤ k) : finitePartialSum x k = ∑ i, x i := by
  apply Finset.sum_congr rfl
  intro i _
  exact if_pos (lt_of_lt_of_le i.isLt hk)

theorem finitePartialSum_snoc {E : Type*} [AddCommMonoid E] {n : ℕ}
    (x : Fin n → E) (y : E) (k : ℕ) :
    finitePartialSum (Fin.snoc x y) k = finitePartialSum x k + if n < k then y else 0 := by
  simp only [finitePartialSum, Fin.sum_univ_castSucc, Fin.val_castSucc,
    Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]

def finiteIncrementPath {d n : ℕ} (start : Space d) (x : Fin n → Space d) : Path d :=
  fun k => start + finitePartialSum x k

theorem measurable_finitePartialSum {E : Type*} [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E] (n k : ℕ) :
    Measurable (fun x : Fin n → E => finitePartialSum x k) := by
  unfold finitePartialSum
  apply Finset.measurable_sum
  intro i _
  by_cases hi : (i : ℕ) < k
  · simpa only [if_pos hi] using (measurable_pi_apply i : Measurable (fun x : Fin n → E => x i))
  · simp only [if_neg hi]
    exact measurable_const

theorem measurable_finiteIncrementPath {d : ℕ} (start : Space d) (n : ℕ) :
    Measurable (finiteIncrementPath (n := n) start) := by
  apply measurable_pi_lambda
  intro k
  exact measurable_const.add (measurable_finitePartialSum n k)

theorem finiteIncrementPath_snoc {d n : ℕ} (start : Space d)
    (x : Fin n → Space d) (y : Space d) :
    finiteIncrementPath start (Fin.snoc x y) =
      appendFrozen n (finiteIncrementPath start x) (finiteIncrementPath start x n + y) := by
  funext k
  simp only [finiteIncrementPath, finitePartialSum_snoc, appendFrozen]
  by_cases hk : k ≤ n
  · simp only [if_pos hk, if_neg (not_lt_of_ge hk), add_zero]
  · simp only [if_neg hk, if_pos (lt_of_not_ge hk)]
    rw [finitePartialSum_eq_sum x (by omega), finitePartialSum_eq_sum x le_rfl]
    abel

theorem iid_increment_split_last {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) => ν)).map
      (fun x => ((fun i : Fin n => x i.castSucc), x (Fin.last n))) =
        (Measure.pi (fun _ : Fin n => ν)).prod ν := by
  have h := (Measure.measurePreserving_swap (μ := ν)
    (ν := Measure.pi (fun _ : Fin n => ν))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n))
  convert h.map_eq using 1
  congr 1
  funext x
  simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.init_def]

/-- The canonical finite product of the original increment law realizes the
same reference path used in the finite comparison, including its frozen tail. -/
theorem iidReferencePathLaw_eq_product_map {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (start : Space d) (n : ℕ) :
    iidReferencePathLaw ν start n =
      (Measure.pi (fun _ : Fin n => ν)).map (finiteIncrementPath start) := by
  induction n with
  | zero =>
      have hf : finiteIncrementPath (n := 0) start = (fun _ => fun _ => start) := by
        funext x k
        simp [finiteIncrementPath, finitePartialSum]
      rw [iidReferencePathLaw, hf]
      simp
  | succ n ih =>
      let split := fun x : Fin (n + 1) → Space d =>
        ((fun i : Fin n => x i.castSucc), x (Fin.last n))
      have hsplit : Measurable split := by fun_prop
      let extend := fun p : (Fin n → Space d) × Space d =>
        appendFrozen n (finiteIncrementPath start p.1) (finiteIncrementPath start p.1 n + p.2)
      have hextend : Measurable extend := (measurable_appendFrozen n).comp
        (((measurable_finiteIncrementPath start n).comp measurable_fst).prodMk
          ((((measurable_pi_apply n).comp (measurable_finiteIncrementPath start n)).comp
            measurable_fst).add measurable_snd))
      have hmap := Measure.map_prod_map (Measure.pi (fun _ : Fin n => ν)) ν
        (measurable_finiteIncrementPath start n) measurable_id
      rw [Measure.map_id] at hmap
      have happend : Measurable (fun p : Path d × Space d => appendFrozen n p.1 (p.1 n + p.2)) :=
        (measurable_appendFrozen n).comp (measurable_fst.prodMk
          (((measurable_pi_apply n).comp measurable_fst).add measurable_snd))
      rw [iidReferencePathLaw, ih, hmap,
        Measure.map_map happend ((measurable_finiteIncrementPath start n).prodMap measurable_id)]
      change ((Measure.pi (fun _ : Fin n => ν)).prod ν).map extend = _
      rw [← iid_increment_split_last ν n, Measure.map_map hextend hsplit]
      congr 1
      funext x
      dsimp [extend, split, Function.comp_def]
      rw [← finiteIncrementPath_snoc]
      congr 1
      exact Fin.snoc_init_self x

theorem finitePartialSum_cons_succ {E : Type*} [AddCommMonoid E] {n : ℕ}
    (y : E) (x : Fin n → E) (k : ℕ) :
    finitePartialSum (Fin.cons y x) (k + 1) = y + finitePartialSum x k := by
  simp only [finitePartialSum, Fin.sum_univ_succ, Fin.val_zero, Nat.zero_lt_succ,
    if_true, Fin.cons_zero, Fin.val_succ, Nat.succ_lt_succ_iff, Fin.cons_succ]

def referenceAfterFirst {d : ℕ} (v : Path d) : Path d :=
  fun k => v (k + 1) - v 1

theorem measurable_referenceAfterFirst {d : ℕ} : Measurable (referenceAfterFirst (d := d)) := by
  apply measurable_pi_lambda
  intro k
  exact (measurable_pi_apply (k + 1)).sub (measurable_pi_apply 1)

theorem finiteIncrementPath_first_tail {d n : ℕ} (start : Space d)
    (x : Fin (n + 1) → Space d) :
    (finiteIncrementPath start x 1 - start, referenceAfterFirst (finiteIncrementPath start x)) =
      (x 0, finiteIncrementPath 0 (Fin.tail x)) := by
  obtain ⟨y, z, rfl⟩ := Fin.exists_cons x
  have hfirst : finiteIncrementPath start (Fin.cons y z) 1 = start + y := by
    change start + finitePartialSum (Fin.cons y z) (0 + 1) = start + y
    rw [finitePartialSum_cons_succ]
    simp [finitePartialSum]
  apply Prod.ext
  · simp [hfirst]
  · funext k
    simp only [Fin.tail_cons]
    change finiteIncrementPath start (Fin.cons y z) (k + 1) -
      finiteIncrementPath start (Fin.cons y z) 1 =
        finiteIncrementPath 0 z k
    rw [hfirst]
    simp only [finiteIncrementPath, finitePartialSum_cons_succ, zero_add]
    abel

theorem iid_increment_split_first {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) => ν)).map (fun x => (x 0, Fin.tail x)) =
      ν.prod (Measure.pi (fun _ : Fin n => ν)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (0 : Fin (n + 1))
  convert h.map_eq using 1
  congr 1

/-- The first reference increment and the whole remaining centered path
have a product law. This discharges the independence used to combine the
first inward-and-avoiding jump with the cyclic event on the remaining jumps. -/
theorem iidReferencePathLaw_first_tail {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (start : Space d) (n : ℕ) :
    (iidReferencePathLaw ν start (n + 1)).map
      (fun v => (v 1 - start, referenceAfterFirst v)) =
        ν.prod (iidReferencePathLaw ν 0 n) := by
  have hread : Measurable (fun v : Path d => (v 1 - start, referenceAfterFirst v)) :=
    ((measurable_pi_apply 1).sub measurable_const).prodMk measurable_referenceAfterFirst
  have hsplit : Measurable (fun x : Fin (n + 1) → Space d => (x 0, Fin.tail x)) := by
    simp only [Fin.tail_def]
    fun_prop
  have hprod := Measure.map_prod_map ν (Measure.pi (fun _ : Fin n => ν))
    measurable_id (measurable_finiteIncrementPath (0 : Space d) n)
  rw [Measure.map_id] at hprod
  rw [iidReferencePathLaw_eq_product_map,
    Measure.map_map hread (measurable_finiteIncrementPath start (n + 1)),
    iidReferencePathLaw_eq_product_map, hprod, ← iid_increment_split_first ν n,
    Measure.map_map (measurable_id.prodMap (measurable_finiteIncrementPath (0 : Space d) n)) hsplit]
  congr 1
  funext x
  exact finiteIncrementPath_first_tail start x

end Capacity
