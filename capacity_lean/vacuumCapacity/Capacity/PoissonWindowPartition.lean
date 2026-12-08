import Capacity.PoissonModel
import Mathlib.Data.Set.Card.Arithmetic

/-! A disjoint refinement of finitely many possibly overlapping Poisson windows.
The count in every original window is reconstructed from its partition pieces. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace Capacity

def windowAtom {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → PoissonWindow d) (s : Finset ι) : PoissonWindow d :=
  ⟨(⋃ i, (E i).1) ∩ ⋂ i, if i ∈ s then (E i).1 else (E i).1ᶜ,
    (MeasurableSet.iUnion (fun i => (E i).2.1)).inter
      (MeasurableSet.iInter (fun i => by
        by_cases hi : i ∈ s
        · simpa only [if_pos hi] using (E i).2.1
        · simpa only [if_neg hi] using (E i).2.1.compl)),
    ((Bornology.isBounded_iUnion.mpr (fun i => (E i).2.2))).subset inter_subset_left⟩

theorem mem_windowAtom {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → PoissonWindow d) (s : Finset ι) (x : Space d) :
    x ∈ (windowAtom E s).1 ↔ (∃ i, x ∈ (E i).1) ∧ ∀ i, x ∈ (E i).1 ↔ i ∈ s := by
  change (x ∈ (⋃ i, (E i).1) ∧ x ∈ ⋂ i, if i ∈ s then (E i).1 else (E i).1ᶜ) ↔ _
  simp only [mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i => ?_⟩
    by_cases hi : i ∈ s <;> simpa [hi] using h i
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i => ?_⟩
    by_cases hi : i ∈ s <;> simpa [hi] using h i

theorem windowAtom_pairwise_disjoint {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → PoissonWindow d) :
    Pairwise (fun s t => Disjoint (windowAtom E s).1 (windowAtom E t).1) := by
  intro s t hst
  refine Set.disjoint_left.mpr ?_
  intro x hxs hxt
  have hs := (mem_windowAtom E s x).mp hxs
  have ht := (mem_windowAtom E t x).mp hxt
  exact hst (Finset.ext (fun i => (hs.2 i).symm.trans (ht.2 i)))

theorem windowAtom_subset_union {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → PoissonWindow d) (s : Finset ι) :
    (windowAtom E s).1 ⊆ ⋃ i, (E i).1 := inter_subset_left

theorem windowAtom_subset_of_mem {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → PoissonWindow d) (s : Finset ι) {i : ι} (hi : i ∈ s) :
    (windowAtom E s).1 ⊆ (E i).1 := by
  intro x hx
  exact ((mem_windowAtom E s x).mp hx).2 i |>.mpr hi

theorem window_eq_iUnion_atoms {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → PoissonWindow d) (i : ι) :
    (E i).1 = ⋃ s : Finset ι, if i ∈ s then (windowAtom E s).1 else ∅ := by
  classical
  ext x
  constructor
  · intro hx
    let s := Finset.univ.filter (fun j => x ∈ (E j).1)
    have his : i ∈ s := by simp [s, hx]
    refine mem_iUnion.mpr ⟨s, ?_⟩
    rw [if_pos his, mem_windowAtom]
    exact ⟨⟨i, hx⟩, fun j => by simp [s]⟩
  · intro hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    by_cases hi : i ∈ s
    · rw [if_pos hi] at hs
      exact windowAtom_subset_of_mem E s hi hs
    · simp [hi] at hs

theorem configurationCount_eq_sum_atoms {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → PoissonWindow d) (i : ι) (q : Configuration d) :
    configurationCount (E i) q =
      ∑ s : Finset ι, if i ∈ s then configurationCount (windowAtom E s) q else 0 := by
  classical
  let F : Finset ι → Set (Space d) := fun s =>
    if i ∈ s then q.1 ∩ (windowAtom E s).1 else ∅
  have hfinite : ∀ s, (F s).Finite := by
    intro s
    dsimp [F]
    split_ifs
    · exact configuration_window_finite q (windowAtom E s)
    · exact finite_empty
  have hdisj : Pairwise (fun s t => Disjoint (F s) (F t)) := by
    intro s t hst
    dsimp [F]
    split_ifs <;> try simp
    exact (windowAtom_pairwise_disjoint E hst).mono inter_subset_right inter_subset_right
  have hunion : q.1 ∩ (E i).1 = ⋃ s, F s := by
    rw [window_eq_iUnion_atoms E i, inter_iUnion]
    congr 1
    funext s
    dsimp [F]
    split_ifs <;> simp
  change (q.1 ∩ (E i).1).ncard = _
  rw [hunion, Set.ncard_iUnion_of_finite hfinite hdisj]
  rw [finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro s _
  dsimp [F, configurationCount]
  split_ifs <;> simp

end Capacity
