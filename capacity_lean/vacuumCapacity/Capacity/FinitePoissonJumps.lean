import Capacity.RelaxedPoissonVoid
import Capacity.PoissonInfinitude

/-! A finite-catalogue no-overshoot estimate for the actual deterministic greedy rule.

The unbounded adaptive history is not covered by this file. The observation branches
are explicitly finite-count events, with the tested window excluded from those observations.
-/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace Capacity

/-- A jump whose open exposed ball contains a given test ball, while all previously
visited points lie in `A`. -/
def freshBallReachEvent {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (start : Ω → Space d) (n : ℕ) (A : Set (Space d)) (z : Space d) (ρ : ℝ) : Set Ω :=
  {ω | ((walkState (config ω).1 (start ω) n).2 : Set (Space d)) ⊆ A ∧
    dist (greedyPath (config ω).1 (start ω) n) z + ρ ≤
      dist (greedyPath (config ω).1 (start ω) n)
        (greedyPath (config ω).1 (start ω) (n + 1))}

theorem UnitPoissonCountLaw.freshBallReachEvent_ae_subset_void {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Ω → Space d) (n : ℕ)
    (A : Set (Space d)) (z : Space d) (ρ : ℝ) :
    freshBallReachEvent config start n A z ρ ≤ᵐ[μ]
      {ω | Disjoint (config ω).1 (ball z ρ \ A)} := by
  filter_upwards [hProcess.ae_infinite hd] with ω hinfinite
  intro hω
  exact greedy_reaches_past_ball_empty (config ω).2 hinfinite (start ω) n z hω.1 hω.2

theorem UnitPoissonCountLaw.relaxed_reach_inter_observation_le
    {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (E : Fin k → PoissonWindow d)
    (hE : Pairwise (fun i j => Disjoint (E i).1 (E j).1))
    (j : Fin k) (I : Finset (Fin k)) (hj : j ∉ I)
    (B : Set (I → ℕ)) (hB : MeasurableSet B)
    (start : Ω → Space d) (n : ℕ)
    {A : Set (Space d)} {z : Space d} {r ρ : ℝ}
    (hwindow : (E j).1 = ball z ρ \ A) (hrelaxed : ThickLocallyRelaxed A z r)
    (hρ : inductionMinRadius d ≤ ρ) (hρr : ρ ≤ r) :
    μ (freshBallReachEvent config start n A z ρ ∩
      (observedCounts config E I ⁻¹' B)) ≤
      ENNReal.ofReal (Real.exp (-(volume (ball z ρ)).toReal / 2)) *
        μ (observedCounts config E I ⁻¹' B) := by
  have hsub : (freshBallReachEvent config start n A z ρ ∩
      (observedCounts config E I ⁻¹' B) : Set Ω) ≤ᵐ[μ]
      ({ω | Disjoint (config ω).1 (ball z ρ \ A)} ∩
        (observedCounts config E I ⁻¹' B) : Set Ω) := by
    filter_upwards [hProcess.freshBallReachEvent_ae_subset_void hd start n A z ρ] with ω hω
    exact fun hx => ⟨hω hx.1, hx.2⟩
  refine (measure_mono_ae hsub).trans ?_
  exact hProcess.relaxed_void_inter_observation_le hd E hE j I hj B hB hwindow hrelaxed hρ hρr

/-- Finite adaptive choice among relaxed fresh regions preserves the void exponent. -/
theorem UnitPoissonCountLaw.selected_relaxed_reach_le
    {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (E : Fin k → PoissonWindow d)
    (hE : Pairwise (fun i j => Disjoint (E i).1 (E j).1))
    (I : Fin k → Finset (Fin k)) (hI : ∀ j, j ∉ I j)
    (B : ∀ j, Set (I j → ℕ)) (hB : ∀ j, MeasurableSet (B j))
    (hbranches : Pairwise (fun i j => Disjoint
      (observedCounts config E (I i) ⁻¹' B i) (observedCounts config E (I j) ⁻¹' B j)))
    (start : Ω → Space d) (n : ℕ) (A : Fin k → Set (Space d))
    (z : Fin k → Space d) (r ρ : Fin k → ℝ)
    (hwindow : ∀ j, (E j).1 = ball (z j) (ρ j) \ A j)
    (hrelaxed : ∀ j, ThickLocallyRelaxed (A j) (z j) (r j))
    (hρ : ∀ j, inductionMinRadius d ≤ ρ j) (hρr : ∀ j, ρ j ≤ r j)
    (v : ℝ) (hv : ∀ j, v ≤ (volume (ball (z j) (ρ j))).toReal / 2) :
    μ (⋃ j, freshBallReachEvent config start n (A j) (z j) (ρ j) ∩
      (observedCounts config E (I j) ⁻¹' B j)) ≤ ENNReal.ofReal (Real.exp (-v)) := by
  have hsub : (⋃ j, freshBallReachEvent config start n (A j) (z j) (ρ j) ∩
      (observedCounts config E (I j) ⁻¹' B j)) ≤ᵐ[μ]
      ⋃ j, {ω | Disjoint (config ω).1 (E j).1} ∩
        (observedCounts config E (I j) ⁻¹' B j) := by
    filter_upwards [hProcess.ae_infinite hd] with ω hinfinite
    intro hω
    obtain ⟨j, hj⟩ := mem_iUnion.mp hω
    refine mem_iUnion.mpr ⟨j, ?_, hj.2⟩
    rw [hwindow j]
    exact greedy_reaches_past_ball_empty (config ω).2 hinfinite (start ω) n (z j) hj.1.1 hj.1.2
  refine (measure_mono_ae hsub).trans
    (hProcess.selected_void_le E hE I hI B hB hbranches v ?_)
  intro j
  rw [hwindow j]
  exact (hv j).trans ((hrelaxed j).fresh_volume_real hd (hρ j) (hρr j))

end Capacity
