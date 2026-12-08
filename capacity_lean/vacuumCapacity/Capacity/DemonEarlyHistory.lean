import Capacity.DemonHistoryAvoidance
import Capacity.OneStepPoissonCoupling

/-! A geometric short-time bound, derived from the Poisson law. A fresh path
can hit the old history only if there is fresh dust in the local part of that
history, or the path leaves the chosen local ball. No jump bound is assumed. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

def finiteVisit {d : ℕ} (A : Set (Space d)) (N : ℕ) : Set (Path d) :=
  {w | ∃ i ∈ Finset.range N, w (i + 1) ∈ A}

theorem measurableSet_finiteVisit {d : ℕ} {A : Set (Space d)}
    (hA : MeasurableSet A) (N : ℕ) : MeasurableSet (finiteVisit A N) := by
  have heq : finiteVisit A N = ⋃ i ∈ Finset.range N,
      (fun w : Path d => w (i + 1)) ⁻¹' A := by ext w; simp [finiteVisit]
  rw [heq]
  exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ =>
    hA.preimage (measurable_pi_apply _)))

theorem UnitPoissonCountLaw.finite_visit_le_local_volume
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (u : Space d) {A : Set (Space d)} (hA : MeasurableSet A) (N : ℕ) (L : ℝ) :
    poissonGreedyLaw μ config u (finiteVisit A N) ≤
      volume (ball u L ∩ A) +
        poissonGreedyLaw μ config u (finiteVisit (ball u L)ᶜ N) := by
  let F : PoissonWindow d :=
    ⟨ball u L ∩ A, isOpen_ball.measurableSet.inter hA,
      isBounded_ball.subset inter_subset_left⟩
  have hsub : {ω | greedyPath (config ω).1 u ∈ finiteVisit A N} ≤ᵐ[μ]
      ({ω | ¬ Disjoint (config ω).1 F.1} ∪
        {ω | greedyPath (config ω).1 u ∈ finiteVisit (ball u L)ᶜ N} : Set Ω) := by
    filter_upwards [hProcess.ae_infinite hd] with ω hi
    intro hw
    obtain ⟨i, hiN, hmem⟩ := hw
    by_cases hball : greedyPath (config ω).1 u (i + 1) ∈ ball u L
    · left
      intro hdisj
      exact Set.disjoint_left.mp hdisj
        (greedyPath_step_spec (config ω).2 hi u i).1 ⟨hball, hmem⟩
    · exact Or.inr ⟨i, hiN, hball⟩
  have hlawA : μ {ω | greedyPath (config ω).1 u ∈ finiteVisit A N} =
      poissonGreedyLaw μ config u (finiteVisit A N) :=
    (hProcess.greedyPath_hasLaw u).measure_eq (measurableSet_finiteVisit hA N)
  have hlawB : μ {ω | greedyPath (config ω).1 u ∈ finiteVisit (ball u L)ᶜ N} =
      poissonGreedyLaw μ config u (finiteVisit (ball u L)ᶜ N) :=
    (hProcess.greedyPath_hasLaw u).measure_eq
      (measurableSet_finiteVisit isOpen_ball.measurableSet.compl N)
  rw [← hlawA, ← hlawB]
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    (add_le_add (hProcess.nonvoid_probability_le_volume F) le_rfl))

theorem UnitPoissonCountLaw.demon_early_history_return_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (r : Demon.Record d) (n N : ℕ) (L : ℝ) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n N} ≤
      volume (ball (r.2 n) L ∩ closure (Demon.history r n)) +
        poissonGreedyLaw μ config (r.2 n) (finiteVisit (ball (r.2 n) L)ᶜ N) := by
  have heq : {w : Path d | (r, w) ∈ Demon.historyHitTest n N} =
      {w | (fun k => r.2 n + w k) ∈ finiteVisit (closure (Demon.history r n)) N} := by
    ext w
    constructor
    · rintro ⟨k, hk, hkN, hmem⟩
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      simpa only [show k - 1 + 1 = k by omega] using hmem
    · rintro ⟨i, hi, hmem⟩
      exact ⟨i + 1, by omega, by have := Finset.mem_range.mp hi; omega, hmem⟩
  rw [heq, hProcess.shifted_origin_event (r.2 n)
    (measurableSet_finiteVisit isClosed_closure.measurableSet N)]
  exact hProcess.finite_visit_le_local_volume hd (r.2 n)
    isClosed_closure.measurableSet N L

/-- The first-step version has an explicit Poisson void error and requires
only a bound on the local volume of the closed swept history. -/
theorem UnitPoissonCountLaw.demon_first_history_return_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (r : Demon.Record d) (n : ℕ) (L : ℝ) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n 1} ≤
      volume (ball (r.2 n) L ∩ closure (Demon.history r n)) +
        ENNReal.ofReal (Real.exp (-(volume (ball (r.2 n) L)).toReal)) := by
  have h := hProcess.demon_early_history_return_le hd r n 1 L
  have htail : poissonGreedyLaw μ config (r.2 n) (finiteVisit (ball (r.2 n) L)ᶜ 1) =
      ENNReal.ofReal (Real.exp (-(volume (ball (r.2 n) L)).toReal)) := by
    have hlaw : μ {ω | greedyPath (config ω).1 (r.2 n) ∈ finiteVisit (ball (r.2 n) L)ᶜ 1} =
        poissonGreedyLaw μ config (r.2 n) (finiteVisit (ball (r.2 n) L)ᶜ 1) :=
      (hProcess.greedyPath_hasLaw (r.2 n)).measure_eq
        (measurableSet_finiteVisit isOpen_ball.measurableSet.compl 1)
    rw [← hlaw]
    simpa only [finiteVisit, Finset.range_one, Finset.mem_singleton, exists_eq_left,
      zero_add, mem_ofPred_eq, mem_compl_iff, mem_ball, not_lt, dist_comm] using
      hProcess.first_greedy_jump_tail hd (r.2 n) L
  rwa [htail] at h

end Capacity
