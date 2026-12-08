import Capacity.Definitions
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.PiLex

/-! A fixed, measurable coordinate order for resolving finite sets of nearest-point ties.
This is a choice of convention for the greedy rule, not a uniqueness assumption on points.
-/

noncomputable section

open Set MeasureTheory

namespace Capacity

def lexPoint {d : ℕ} (x : Space d) : Lex (Fin d → ℝ) := toLex (fun i => x i)

theorem lexPoint_injective {d : ℕ} : Function.Injective (lexPoint : Space d → _) := by
  intro x y h
  ext i
  exact congrFun h i

theorem lexPoint_add_lt_iff {d : ℕ} (a x y : Space d) :
    lexPoint (a + x) < lexPoint (a + y) ↔ lexPoint x < lexPoint y := by
  change (∃ i : Fin d, (∀ j, j < i → a j + x j = a j + y j) ∧ a i + x i < a i + y i) ↔
    (∃ i : Fin d, (∀ j, j < i → x j = y j) ∧ x i < y i)
  simp only [add_left_cancel_iff, add_lt_add_iff_left]

theorem lexPoint_add_le_iff {d : ℕ} (a x y : Space d) :
    lexPoint (a + x) ≤ lexPoint (a + y) ↔ lexPoint x ≤ lexPoint y := by
  rw [← not_lt, ← not_lt]
  exact not_congr (lexPoint_add_lt_iff a y x)

theorem measurableSet_lexPoint_lt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x y : Ω → Space d} (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {ω | lexPoint (x ω) < lexPoint (y ω)} := by
  have hcoord (i : Fin d) : Measurable (fun ω => x ω i) ∧ Measurable (fun ω => y ω i) :=
    ⟨(EuclideanSpace.proj i).continuous.measurable.comp hx,
      (EuclideanSpace.proj i).continuous.measurable.comp hy⟩
  change MeasurableSet {ω | ∃ i : Fin d, (∀ j, j < i → x ω j = y ω j) ∧ x ω i < y ω i}
  simp_rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  have heq : MeasurableSet {ω | ∀ j, j < i → x ω j = y ω j} := by
    simp_rw [ofPred_forall]
    exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
      measurableSet_eq_fun (hcoord j).1 (hcoord j).2))
  exact heq.inter (measurableSet_lt (hcoord i).1 (hcoord i).2)

theorem measurableSet_lexPoint_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x y : Ω → Space d} (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {ω | lexPoint (x ω) ≤ lexPoint (y ω)} := by
  convert (measurableSet_lexPoint_lt hy hx).compl using 1
  ext ω
  exact (not_lt : (¬ lexPoint (y ω) < lexPoint (x ω)) ↔
    lexPoint (x ω) ≤ lexPoint (y ω)).symm

def finiteLexChoice {d : ℕ} (S : Set (Space d)) : Space d := by
  classical
  exact if h : ∃ y ∈ S, ∀ z ∈ S, lexPoint y ≤ lexPoint z then h.choose else 0

theorem finiteLexChoice_spec {d : ℕ} {S : Set (Space d)}
    (hfinite : S.Finite) (hne : S.Nonempty) :
    finiteLexChoice S ∈ S ∧ ∀ z ∈ S, lexPoint (finiteLexChoice S) ≤ lexPoint z := by
  have h := Set.exists_min_image S lexPoint hfinite hne
  simp only [finiteLexChoice, dif_pos h]
  exact h.choose_spec

theorem finiteLexChoice_eq_of_minimal {d : ℕ} {S : Set (Space d)}
    (hfinite : S.Finite) {y : Space d} (hy : y ∈ S)
    (hmin : ∀ z ∈ S, lexPoint y ≤ lexPoint z) : finiteLexChoice S = y := by
  have h := finiteLexChoice_spec hfinite ⟨y, hy⟩
  exact lexPoint_injective (le_antisymm (h.2 y hy) (hmin _ h.1))

end Capacity
