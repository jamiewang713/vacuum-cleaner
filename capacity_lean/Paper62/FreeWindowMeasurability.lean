import Paper62.FreeWindowTransfer

/-! Borel full-space relaxation tests at ordinary landings. -/
noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal Classical
namespace Capacity.Paper62
variable {d : ℕ}

theorem measurableSet_free_relaxed (n : ℕ) (s₀ : ℝ) :
    MeasurableSet {W : Path d | ∀ s, s₀ ≤ s →
      protectedMass univ (freeQuery W) n (ball (W n) s) ≤ ENNReal.ofReal (s^6)} := by
  let R (k : ℕ) : ℝ := (k:ℝ)+1
  let D (k : ℕ) := ball (0 : Space d) (4*R k)
  let proj (k : ℕ) (W : Path d) := fun i => (freeQuery W i).project (D k)
  have eq (W : Path d) : (∀ s, s₀ ≤ s → protectedMass univ (freeQuery W) n (ball (W n) s) ≤ ENNReal.ofReal (s^6)) ↔
      ∀ k : ℕ, W n ∈ ball 0 (2*R k) → ∀ s ∈ Icc s₀ (R k),
        protectedMass (D k) (proj k W) n (ball (W n) s) ≤ ENNReal.ofReal (s^6) := by
    constructor
    · intro h k inside s hs
      exact (free_core_mass 0 _ (by dsimp [R]; linarith [Nat.cast_nonneg (α:=ℝ) k]) inside hs.2 W n).le.trans (h s hs.1)
    · intro h s hs
      obtain ⟨k,hk⟩ := exists_nat_gt (max s (dist (W n) 0))
      have one : 1 ≤ R k := by dsimp [R]; linarith [Nat.cast_nonneg (α:=ℝ) k]
      have inside : W n ∈ ball 0 (2*R k) := mem_ball.mpr (by dsimp [R]; linarith [le_max_right s (dist (W n) 0),Nat.cast_nonneg (α:=ℝ) k])
      have top : s ≤ R k := by dsimp [R]; linarith [le_max_left s (dist (W n) 0)]
      rw [← free_core_mass 0 _ one inside top]
      exact h k inside s ⟨hs,top⟩
  simp_rw [eq]
  rw [ofPred_forall]
  apply MeasurableSet.iInter; intro k
  have near : MeasurableSet {W : Path d | W n ∈ ball 0 (2*R k)} := measurableSet_ball.preimage (measurable_pi_apply n)
  exact near.imp (measurableSet_all_relaxed_radii (D:=D k) isBounded_ball
    (measurable_projected_trace (D k) measurableSet_ball) n (measurable_pi_apply n) s₀ (R k))

theorem measurableSet_freeRelaxationWindow (b s₀ δ : ℝ) (u L : ℕ) :
    MeasurableSet {W : Path d | freeRelaxationWindow W b s₀ δ u L} := by
  simp only [freeRelaxationWindow,ofPred_and]
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_pi_apply (u+j)).dist (measurable_pi_apply (u+j+1))) measurable_const
  · apply measurableSet_le (measurable_const (a:=min L ⌈0.9*(L:ℝ)+1⌉₊))
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
      (measurableSet_free_relaxed (u+j+1) s₀) measurable_const measurable_const

theorem measurableSet_failed_free_windows (b s₀ δ : ℝ) (n L : ℕ) :
    MeasurableSet {W : Path d | ∃ u ≤ n, ¬ freeRelaxationWindow W b s₀ δ u L} := by
  simp only [ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun u => (MeasurableSet.const (u ≤ n)).inter
    (measurableSet_freeRelaxationWindow b s₀ δ u L).compl

/-- The window exception depends only on the path marginal, allowing
its use for each walk on a common stream of future innovations. -/
theorem free_window_failure_of_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hc : Measurable cfg) (start : Space d)
    {ρ : Measure X} {Y : X → Path d} (mY : Measurable Y) (law : ρ.map Y = poissonGreedyLaw μ cfg start)
    (b s₀ δ : ℝ) (n L : ℕ) :
    ρ {z | ∃ u ≤ n, ¬ freeRelaxationWindow (Y z) b s₀ δ u L} =
      μ {z | ∃ u ≤ n, ¬ freeRelaxationWindow (greedyPath (cfg z).1 start) b s₀ δ u L} := by
  let B := {W : Path d | ∃ u ≤ n, ¬ freeRelaxationWindow W b s₀ δ u L}
  change ρ (Y ⁻¹' B) = μ ((fun z => greedyPath (cfg z).1 start) ⁻¹' B)
  have mb := measurableSet_failed_free_windows (d:=d) b s₀ δ n L
  rw [← Measure.map_apply mY mb,law,poissonGreedyLaw,Measure.map_apply (measurable_greedyPath hc measurable_const) mb]

end Capacity.Paper62
