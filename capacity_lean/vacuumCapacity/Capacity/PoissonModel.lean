import Capacity.GreedyWalk
import Mathlib.Data.Set.Card
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic

/-! The standard finite-dimensional count specification of the original Poisson model.

A configuration is a locally finite set. For each bounded Borel window its count has
Poisson law with rate equal to volume, and counts in finitely many pairwise disjoint windows
are independent. These are the defining count laws of the unit-intensity Poisson process,
not a conditional fresh-set estimate or an additional capacity assumption. Construction of
the process remains separate; GreedyMeasurability proves measurability of its greedy path.
-/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace Capacity

abbrev Configuration (d : ℕ) := {S : Set (Space d) // LocallyFiniteConfiguration S}

abbrev PoissonWindow (d : ℕ) :=
  {E : Set (Space d) // MeasurableSet E ∧ Bornology.IsBounded E}

theorem configuration_window_finite {d : ℕ} (q : Configuration d) (E : PoissonWindow d) :
    (q.1 ∩ E.1).Finite := by
  obtain ⟨r, hr⟩ := E.2.2.subset_closedBall (0 : Space d)
  exact (q.2 0 r).subset (fun _ hz => ⟨hz.1, hr hz.2⟩)

def configurationCount {d : ℕ} (E : PoissonWindow d) (q : Configuration d) : ℕ :=
  (q.1 ∩ E.1).ncard

theorem configurationCount_eq_zero_iff {d : ℕ} (E : PoissonWindow d) (q : Configuration d) :
    configurationCount E q = 0 ↔ Disjoint q.1 E.1 := by
  rw [configurationCount, Set.ncard_eq_zero (configuration_window_finite q E)]
  exact disjoint_iff_inter_eq_empty.symm

def poissonWindowRate {d : ℕ} (E : PoissonWindow d) : ℝ≥0 := (volume E.1).toNNReal

theorem poissonWindowRate_coe {d : ℕ} (E : PoissonWindow d) :
    (poissonWindowRate E : ℝ) = (volume E.1).toReal := rfl

theorem poissonWindow_volume_ne_top {d : ℕ} (E : PoissonWindow d) : volume E.1 ≠ ∞ :=
  E.2.2.measure_lt_top.ne

structure UnitPoissonCountLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) : Prop where
  count_law : ∀ E : PoissonWindow d,
    HasLaw (fun ω => configurationCount E (config ω)) (poissonMeasure (poissonWindowRate E)) μ
  independent_counts : ∀ (n : ℕ) (E : Fin n → PoissonWindow d),
    Pairwise (fun i j => Disjoint (E i).1 (E j).1) →
      iIndepFun (fun i ω => configurationCount (E i) (config ω)) μ

theorem UnitPoissonCountLaw.isProbabilityMeasure {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) : IsProbabilityMeasure μ :=
  (hProcess.count_law ⟨∅, MeasurableSet.empty, Bornology.isBounded_empty⟩).isProbabilityMeasure

theorem poisson_zero_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) μ) :
    μ {ω | X ω = 0} = ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
  calc
    _ = poissonMeasure r {0} := hX.measure_eq (measurableSet_singleton 0)
    _ = _ := by simp [poissonMeasure_singleton]

theorem UnitPoissonCountLaw.void_probability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (E : PoissonWindow d) :
    μ {ω | Disjoint (config ω).1 E.1} = ENNReal.ofReal (Real.exp (-(volume E.1).toReal)) := by
  have hset : {ω | Disjoint (config ω).1 E.1} = {ω | configurationCount E (config ω) = 0} := by
    ext ω
    exact (configurationCount_eq_zero_iff E (config ω)).symm
  rw [hset, poisson_zero_probability (hProcess.count_law E), poissonWindowRate_coe]

end Capacity
