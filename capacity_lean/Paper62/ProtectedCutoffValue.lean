import Paper62.ProtectedRadiusValue
import Paper62.ProtectedProductIntegral

/-! The ongoing local value for fixed continuation rewards. After
survival to a radius a, a later feasible cutoff can still be preselected.
Taking its supremum gives the interval Bellman inequalities on page 9. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62

/-- b is the continuation reward at a feasible no-hit cutoff, multiplied
by survival to that cutoff. The measure ν weights discovered atoms
by their continuation rewards. The value includes survival to a. -/
def ongoingCutoffValue (K : Set ℝ) (b : ℝ → ℝ) (ν : Measure ℝ) (a : ℝ) :=
  sSup ((fun l => b l + ν.real (Ioc a l)) '' (K ∩ Ici a))

private theorem value_bdd (K : Set ℝ) (b : ℝ → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hb : ∀ l ∈ K, b l ≤ 1) (a : ℝ) :
    BddAbove ((fun l => b l + ν.real (Ioc a l)) '' (K ∩ Ici a)) := by
  refine ⟨1+ν.real univ,?_⟩
  rintro _ ⟨l,hl,rfl⟩
  exact add_le_add (hb l hl.1) (measureReal_mono (subset_univ _) (measure_ne_top _ _))

theorem cutoff_reward_le_ongoing (K : Set ℝ) (b : ℝ → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hb : ∀ l ∈ K, b l ≤ 1) {a l : ℝ} (hl : l ∈ K) (hal : a ≤ l) :
    b l + ν.real (Ioc a l) ≤ ongoingCutoffValue K b ν a :=
  le_csSup (value_bdd K b ν hb a) ⟨l,⟨hl,hal⟩,rfl⟩

/-- The search may continue past an infeasible intermediate radius.
The proof uses the same eventual cutoff on both sides. -/
theorem ongoingCutoffValue_interval (K : Set ℝ) (b : ℝ → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hb : ∀ l ∈ K, b l ≤ 1) {a t : ℝ} (hat : a ≤ t) (ht : ∃ l ∈ K, t ≤ l) :
    ongoingCutoffValue K b ν t + ν.real (Ioc a t) ≤ ongoingCutoffValue K b ν a := by
  apply (le_sub_iff_add_le).mp
  obtain ⟨l,hl,htl⟩ := ht
  apply csSup_le (Set.Nonempty.image _ (show (K ∩ Ici t).Nonempty from ⟨l,hl,htl⟩))
  rintro _ ⟨v,hv,rfl⟩
  apply (le_sub_iff_add_le).mpr
  have hd : ν.real (Ioc a v) = ν.real (Ioc a t) + ν.real (Ioc t v) := by
    rw [← Ioc_union_Ioc_eq_Ioc hat hv.2,measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have h := cutoff_reward_le_ongoing K b ν hb hv.1 (hat.trans hv.2)
  rw [hd] at h
  linarith

/-- The global one-query product bound with the ongoing values constructed
from feasible cutoffs and local first-hit measures. -/
theorem protected_cutoff_product_bound {d : ℕ} (hd : 0 < d) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (U : ι → Set (Space d)) (hU : ∀ i, MeasurableSet (U i))
    (hu : ∀ i, Bornology.IsBounded (U i)) (c : Space d) (g : ι → Space d → ℝ)
    (hg : ∀ i w, w ∈ U i → g i w ≤ 1) (K : ι → Set ℝ) (b : ι → ℝ → ℝ)
    (hpay : ∀ i l, l ∈ K i → 0 ≤ b i l ∧ b i l ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hK : ∀ i ∈ I, ∃ l ∈ K i, L ≤ l) :
    let ν (i : ι) := winningRadiusMeasure (U i) c (g i)
    let F (i : ι) := ongoingCutoffValue (K i) (b i) (ν i)
    (∏ i ∈ I, F i L) + ∑ i ∈ I, ∫ r in Ioc 0 L, ∏ j ∈ I.erase i, F j r ∂ν i ≤ ∏ i ∈ I, F i 0 := by
  intro ν F
  let _ (i : ι) : IsFiniteMeasure (ν i) := winningRadiusMeasure_finite (hU i) (hu i) c (g i) (hg i)
  let _ (i : ι) : NullSingletonClass (ν i) := winningRadiusMeasure_null_singletons hd _ _ _
  have h₁ (i : ι) (l : ℝ) (hl : l ∈ K i) := (hpay i l hl).2
  apply protected_query_product_integral I F ν hL
  · intro i hi a ha
    obtain ⟨l,hl,hlL⟩ := hK i hi
    exact (add_nonneg (hpay i l hl).1 measureReal_nonneg).trans
      (cutoff_reward_le_ongoing (K i) (b i) (ν i) (h₁ i) hl (ha.2.trans hlL))
  · intro i hi a t _ hat ht
    obtain ⟨l,hl,hlL⟩ := hK i hi
    exact ongoingCutoffValue_interval (K i) (b i) (ν i) (h₁ i) hat.le ⟨l,hl,ht.trans hlL⟩

end Capacity.Paper62
