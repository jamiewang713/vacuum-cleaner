import Capacity.GreedyLocality
import Capacity.ConfigurationInformation
import Capacity.PoissonInfinitude

/-! Exterior reconstruction of observations of a revealed greedy prefix.

For an infinite configuration, a bounded window which avoids the thickened history can
be erased before computing the prefix. Conversely, if it avoids the history computed
after erasure, putting its points back cannot alter that prefix. Thus the avoidance
test itself, together with every predicate of the prefix, is invariant under erasure.

For a measurable such observation, the Poisson void factorization follows from the
original count laws. GreedyMeasurability supplies selected-point measurability separately.
Measurability of the guarded history event used here must still be proved for concrete
observations; it is not added to the model or the main theorem's inputs.
-/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace Capacity

theorem LocallyFiniteConfiguration.mono {d : ℕ} {S S' : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hsub : S' ⊆ S) :
    LocallyFiniteConfiguration S' :=
  fun u r => (hlocal u r).subset (fun _ hy => ⟨hsub hy.1, hy.2⟩)

theorem infinite_sdiff_of_locallyFinite {d : ℕ} {S F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (hF : Bornology.IsBounded F) : (S \ F).Infinite := by
  obtain ⟨r, hr⟩ := hF.subset_closedBall (0 : Space d)
  have hfinite : (S ∩ F).Finite :=
    (hlocal 0 r).subset (fun _ hy => ⟨hy.1, hr hy.2⟩)
  have heq : S \ (S ∩ F) = S \ F := by ext y; simp only [mem_sdiff, mem_inter_iff]; tauto
  rw [← heq]
  exact hinfinite.sdiff hfinite

/-- An observation of the entire prefix, guarded by the window's being unexamined. -/
def prefixObservationOutside {d : ℕ} (F : Set (Space d))
    (start : Space d) (n : ℕ) (ε : ℝ)
    (P : (ℕ → Space d × Finset (Space d)) → Prop) : Set (Configuration d) :=
  {q | Disjoint F (cthickening ε (sweptHistory q.1 start n)) ∧
    P (fun k => walkState q.1 start (min k n))}

theorem prefixObservationOutside_erase_iff {d : ℕ} (F : PoissonWindow d)
    (start : Space d) (n : ℕ) (ε : ℝ)
    (P : (ℕ → Space d × Finset (Space d)) → Prop)
    (q : Configuration d) (hinfinite : q.1.Infinite) :
    q ∈ prefixObservationOutside F.1 start n ε P ↔
      restrictConfiguration F.1ᶜ q ∈ prefixObservationOutside F.1 start n ε P := by
  have hlocal' := q.2.mono (show q.1 \ F.1 ⊆ q.1 from sdiff_subset)
  have hinfinite' := infinite_sdiff_of_locallyFinite q.2 hinfinite F.2.2
  have hagree : q.1 \ F.1 = (q.1 \ F.1) \ F.1 := by ext y; simp
  change (Disjoint F.1 (cthickening ε (sweptHistory q.1 start n)) ∧
    P (fun k => walkState q.1 start (min k n))) ↔
    (Disjoint F.1 (cthickening ε (sweptHistory (q.1 \ F.1) start n)) ∧
    P (fun k => walkState (q.1 \ F.1) start (min k n)))
  constructor
  · rintro ⟨hdisj, hP⟩
    have hprefix := walkState_prefix_eq_of_disjoint_thickened_history q.2 hinfinite
      start n hagree ε hdisj
    have hhist := sweptHistory_eq_of_walkState_prefix_eq start n hprefix
    refine ⟨by rwa [← hhist], ?_⟩
    have hfun : (fun k => walkState q.1 start (min k n)) =
        (fun k => walkState (q.1 \ F.1) start (min k n)) :=
      funext (fun k => hprefix _ (min_le_right k n))
    rwa [← hfun]
  · rintro ⟨hdisj, hP⟩
    have hprefix := walkState_prefix_eq_of_disjoint_thickened_history hlocal' hinfinite'
      start n hagree.symm ε hdisj
    have hhist := sweptHistory_eq_of_walkState_prefix_eq start n hprefix
    refine ⟨by rwa [← hhist], ?_⟩
    have hfun : (fun k => walkState (q.1 \ F.1) start (min k n)) =
        (fun k => walkState q.1 start (min k n)) :=
      funext (fun k => hprefix _ (min_le_right k n))
    rwa [← hfun]

/-- Locality proves exterior reconstruction; the original count laws then prove the
void identity. The measurable observation premise is explicit and local to this lemma. -/
theorem UnitPoissonCountLaw.void_inter_prefixObservationOutside {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (F : PoissonWindow d) (start : Space d) (n : ℕ) (ε : ℝ)
    (P : (ℕ → Space d × Finset (Space d)) → Prop)
    (hB : MeasurableSet (prefixObservationOutside F.1 start n ε P)) :
    μ ({ω | Disjoint (config ω).1 F.1} ∩
      {ω | config ω ∈ prefixObservationOutside F.1 start n ε P}) =
      ENNReal.ofReal (Real.exp (-(volume F.1).toReal)) *
        μ {ω | config ω ∈ prefixObservationOutside F.1 start n ε P} := by
  have heq : {ω | config ω ∈ prefixObservationOutside F.1 start n ε P} =ᵐ[μ]
      {ω | restrictConfiguration F.1ᶜ (config ω) ∈
        prefixObservationOutside F.1 start n ε P} := by
    filter_upwards [hProcess.ae_infinite hd] with ω hinfinite
    exact propext (prefixObservationOutside_erase_iff F start n ε P (config ω) hinfinite)
  have hinter : (fun ω => Disjoint (config ω).1 F.1 ∧
      config ω ∈ prefixObservationOutside F.1 start n ε P) =ᵐ[μ]
      (fun ω => Disjoint (config ω).1 F.1 ∧
      restrictConfiguration F.1ᶜ (config ω) ∈
        prefixObservationOutside F.1 start n ε P) := by
    filter_upwards [heq] with ω hω
    exact congrArg (fun p : Prop => Disjoint (config ω).1 F.1 ∧ p) hω
  exact (measure_congr hinter).trans
    ((hProcess.void_inter_exterior_configuration F _ hB).trans
      (congrArg (fun m : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-(volume F.1).toReal)) * m)
        (measure_congr heq).symm))

end Capacity
