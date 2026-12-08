import Capacity.GreedyBallOverlap
import Capacity.FirstPoissonJump
import Capacity.GreedyContinuation

/-! A quantitative one-step comparison, using the independent Poisson draw
in the proved next-point transition. This is a bound for every fixed greedy
history whose preceding jumps satisfy a radius cap. FiniteComparisonLaw and
FiniteComparisonError iterate this sampler and account for cap violations.
The long-time concatenation estimate remains a separate task. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem UnitPoissonCountLaw.nonvoid_probability_le_volume {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : PoissonWindow d) :
    μ {ω | ¬ Disjoint (config ω).1 E.1} ≤ volume E.1 := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hnull : NullMeasurableSet {ω | Disjoint (config ω).1 E.1} μ := by
    simpa only [Set.preimage, Set.mem_singleton_iff,
      ← configurationCount_eq_zero_iff E] using
      (hProcess.count_law E).aemeasurable.nullMeasurableSet_preimage
        (measurableSet_singleton (0 : ℕ))
  calc
    _ = 1 - ENNReal.ofReal (Real.exp (-(volume E.1).toReal)) := by
      change μ {ω | Disjoint (config ω).1 E.1}ᶜ = _
      rw [measure_compl₀ hnull (measure_ne_top μ _), measure_univ,
        hProcess.void_probability E]
    _ = ENNReal.ofReal (1 - Real.exp (-(volume E.1).toReal)) := by
      rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (volume E.1).toReal := by
      apply ENNReal.ofReal_le_ofReal
      have h := Real.add_one_le_exp (-(volume E.1).toReal)
      linarith
    _ = _ := ENNReal.ofReal_toReal (poissonWindow_volume_ne_top E)

/-- Share one fresh Poisson configuration between the full-space nearest
point and the nearest point outside F. A discrepancy at radius below rho
requires a Poisson point in F intersected with that ball. -/
theorem UnitPoissonCountLaw.one_step_erasure_failure_le {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (u : Space d) {F : Set (Space d)} (hF : MeasurableSet F) (ρ : ℝ) :
    μ {ω | greedyPath ((config ω).1 \ F) u 1 ≠ greedyPath (config ω).1 u 1 ∨
      ρ ≤ dist u (greedyPath (config ω).1 u 1)} ≤
      volume (ball u ρ ∩ F) +
        ENNReal.ofReal (Real.exp (-(volume (ball u ρ)).toReal)) := by
  let E : PoissonWindow d :=
    ⟨ball u ρ ∩ F, isOpen_ball.measurableSet.inter hF,
      isBounded_ball.subset inter_subset_left⟩
  have hsub : {ω | greedyPath ((config ω).1 \ F) u 1 ≠ greedyPath (config ω).1 u 1 ∨
      ρ ≤ dist u (greedyPath (config ω).1 u 1)} ≤ᵐ[μ]
      ({ω | ¬ Disjoint (config ω).1 E.1} ∪
        {ω | ρ ≤ dist u (greedyPath (config ω).1 u 1)} : Set Ω) := by
    filter_upwards [hProcess.ae_infinite hd] with ω hi
    intro hbad
    by_cases hlarge : ρ ≤ dist u (greedyPath (config ω).1 u 1)
    · exact Or.inr hlarge
    · left
      intro hvoid
      have havoid : greedyPath (config ω).1 u 1 ∉ F := by
        intro hmem
        apply Set.disjoint_left.mp hvoid
          (greedyPath_step_spec (config ω).2 hi u 0).1
        exact ⟨by simpa only [mem_ball, dist_comm] using lt_of_not_ge hlarge, hmem⟩
      have heq : greedyPath ((config ω).1 \ F) u 1 = greedyPath (config ω).1 u 1 :=
        nearestUnvisited_erase_of_not_mem (config ω).2 hi u {u} havoid
      exact hbad.elim (fun h => h heq) hlarge
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    (add_le_add (hProcess.nonvoid_probability_le_volume E)
      (hProcess.first_greedy_jump_tail hd u ρ).le))

/-- The one-step sampling error for every realizable radius-capped history.
The only stochastic premises are the defining unit Poisson count laws. -/
theorem UnitPoissonCountLaw.greedy_history_one_step_failure_le {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {S : Set (Space d)} (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hcap : ∀ i < n,
      dist (greedyPath S start i) (greedyPath S start (i + 1)) ≤ ρ) :
    μ {ω |
      greedyPath ((config ω).1 \ closure (sweptHistory S start n))
        (greedyPath S start n) 1 ≠
          greedyPath (config ω).1 (greedyPath S start n) 1 ∨
      ρ ≤ dist (greedyPath S start n)
        (greedyPath (config ω).1 (greedyPath S start n) 1)} ≤
      n * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)) +
        ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal)) := by
  have h := hProcess.one_step_erasure_failure_le hd (greedyPath S start n)
    (F := closure (sweptHistory S start n)) isClosed_closure.measurableSet ρ
  rw [Measure.addHaar_ball_center volume (greedyPath S start n) ρ] at h
  exact h.trans (add_le_add
    (greedy_closed_history_overlap hd hlocal hinfinite start n hρ hcap) le_rfl)

end Capacity
