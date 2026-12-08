import Capacity.GreedyLocality
import Capacity.PoissonModel
import Mathlib.Topology.Bases

/-! A fixed countable family approximates every open fresh region from inside in volume.
Finite unions of bounded basis elements form the family. The same family works for all
positions, radii and histories, so the continuously varying geometry does not require an
uncountable union in the later Poisson argument. Selecting a branch measurably and using
only its exterior information remains a separate stochastic task.
-/

noncomputable section

open MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal

namespace Capacity

abbrev FreshBasisIndex (d : ℕ) := countableBasis (Space d) × ℕ

def freshBasisWindow {d : ℕ} (i : FreshBasisIndex d) : PoissonWindow d :=
  ⟨i.1.1 ∩ ball 0 (i.2 : ℝ),
    ((isOpen_of_mem_countableBasis i.1.2).inter isOpen_ball).measurableSet,
    isBounded_ball.subset inter_subset_right⟩

abbrev FreshWindowIndex (d : ℕ) := Finset (FreshBasisIndex d)

def freshCandidateWindow {d : ℕ} (s : FreshWindowIndex d) : PoissonWindow d :=
  ⟨⋃ i ∈ s, (freshBasisWindow i).1,
    s.measurableSet_biUnion (fun i _ => (freshBasisWindow i).2.1),
    (Bornology.isBounded_biUnion_finset _).mpr (fun i _ => (freshBasisWindow i).2.2)⟩

theorem freshBasisWindow_isOpen {d : ℕ} (i : FreshBasisIndex d) :
    IsOpen (freshBasisWindow i).1 :=
  (isOpen_of_mem_countableBasis i.1.2).inter isOpen_ball

theorem freshCandidateWindow_isOpen {d : ℕ} (s : FreshWindowIndex d) :
    IsOpen (freshCandidateWindow s).1 :=
  isOpen_biUnion (fun i _ => freshBasisWindow_isOpen i)

theorem exists_freshBasisWindow_subset {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    {x : Space d} (hx : x ∈ U) :
    ∃ i : FreshBasisIndex d, x ∈ (freshBasisWindow i).1 ∧ (freshBasisWindow i).1 ⊆ U := by
  obtain ⟨b, hb, hxb, hbU⟩ :=
    (isBasis_countableBasis (Space d)).exists_subset_of_mem_open hx hU
  obtain ⟨m, hm⟩ := exists_nat_gt (dist x (0 : Space d))
  exact ⟨(⟨b, hb⟩, m), ⟨hxb, hm⟩, inter_subset_left.trans hbU⟩

/-- Every strict volume target below an open set's volume is attained by a candidate
contained in that set. No bound on the complexity of the open set is needed. -/
theorem exists_freshCandidateWindow_subset_volume_gt {d : ℕ}
    {U : Set (Space d)} (hU : IsOpen U) {v : ℝ≥0∞} (hv : v < volume U) :
    ∃ s : FreshWindowIndex d, (freshCandidateWindow s).1 ⊆ U ∧
      v < volume (freshCandidateWindow s).1 := by
  classical
  let J := {i : FreshBasisIndex d // (freshBasisWindow i).1 ⊆ U}
  let f : Finset J → Set (Space d) := fun s => ⋃ i ∈ s, (freshBasisWindow i.1).1
  have hmono : Monotone f := by
    intro s t hst x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hst hi, hxi⟩
  have hcover : (⋃ s, f s) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hs
      exact i.2 hxi
    · intro hx
      obtain ⟨i, hxi, hiU⟩ := exists_freshBasisWindow_subset hU hx
      let j : J := ⟨i, hiU⟩
      exact mem_iUnion.mpr ⟨{j}, mem_iUnion₂.mpr ⟨j, Finset.mem_singleton_self _, hxi⟩⟩
  have hsup : v < ⨆ s, volume (f s) := by
    rw [← hmono.measure_iUnion, hcover]
    exact hv
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hsup
  let t : FreshWindowIndex d := s.image Subtype.val
  have heq : (freshCandidateWindow t).1 = f s := by
    ext x
    simp only [freshCandidateWindow, t, f, mem_iUnion, Finset.mem_image]
    aesop
  refine ⟨t, ?_, ?_⟩
  · rw [heq]
    exact (subset_iUnion f s).trans hcover.subset
  · rwa [heq]

/-- Thickened relaxation gives candidates with volume arbitrarily close to half a ball.
Every such candidate avoids the thickened history and therefore preserves its prefix. -/
theorem ThickLocallyRelaxed.exists_freshCandidate_preserving_prefix {d : ℕ} (hd : 0 < d)
    {S : Set (Space d)} (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) {z : Space d} {r ρ : ℝ}
    (hrelaxed : ThickLocallyRelaxed (sweptHistory S start n) z r)
    (hρ : inductionMinRadius d ≤ ρ) (hρr : ρ ≤ r)
    {v : ℝ≥0∞} (hv : v < volume (ball z ρ) / 2) :
    ∃ s : FreshWindowIndex d, (freshCandidateWindow s).1 ⊆ ball z ρ ∧
      Disjoint (freshCandidateWindow s).1
        (cthickening (Real.sqrt d) (sweptHistory S start n)) ∧
      v < volume (freshCandidateWindow s).1 ∧
      ∀ k ≤ n, walkState S start k = walkState (S \ (freshCandidateWindow s).1) start k := by
  have hvol := hv.trans_le (hrelaxed.thickened_fresh_volume hd hρ hρr)
  obtain ⟨s, hsub, hs⟩ := exists_freshCandidateWindow_subset_volume_gt
    (isOpen_ball.sdiff isClosed_cthickening) hvol
  have hdisj : Disjoint (freshCandidateWindow s).1
      (cthickening (Real.sqrt d) (sweptHistory S start n)) :=
    Set.disjoint_left.mpr (fun _ hx hy => (hsub hx).2 hy)
  exact ⟨s, hsub.trans sdiff_subset, hdisj, hs,
    walkState_prefix_eq_erase_of_disjoint_thickened_history hlocal hinfinite
      start n (Real.sqrt d) hdisj⟩

end Capacity
