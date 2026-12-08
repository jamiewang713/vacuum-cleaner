import Capacity.FirstVisitInformation
import Capacity.ExpandedDiscoveryGeometry

/-! Auxiliary first visits to the slightly expanded discovery balls.
The source weights, grid cells, and capacity are unchanged. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Parameters

def expandedFirstCellDiscovery {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (v : Path d) (n : ℕ) : Prop :=
  ∃ k : GridIndex d, p.preEscapable law (pathHistory v n) q k ∧
    volume (ball (p.gridCenter k) p.discoveryRadius ∩ pathHistory v n) ≤ 1 / 4 ∧
    v n ∈ ball (p.gridCenter k) p.discoveryRadius ∧
    ∀ j < n, v j ∉ ball (p.gridCenter k) p.discoveryRadius

theorem measurableSet_expandedFirstCellDiscovery {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) (n : ℕ) :
    MeasurableSet {v : Path d | p.expandedFirstCellDiscovery law q v n} := by
  simp only [expandedFirstCellDiscovery, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro k
  have hvol : Measurable (fun v : Path d =>
      volume (ball (p.gridCenter k) p.discoveryRadius ∩ pathHistory v n)) := by
    simpa only [inter_comm] using measurable_local_pathHistory_volume n measurableSet_ball
  exact (p.measurableSet_preEscapable_pathHistory law q n k).inter
    ((measurableSet_le hvol measurable_const).inter
      ((measurableSet_ball.preimage (measurable_pi_apply n)).inter
        (MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
          (measurableSet_ball.preimage (measurable_pi_apply j)).compl)))))

theorem expandedFirstCellDiscovery_frozen {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (v : Path d) (n : ℕ) :
    p.expandedFirstCellDiscovery law q (fun j => v (min j n)) n ↔
      p.expandedFirstCellDiscovery law q v n := by
  simp only [expandedFirstCellDiscovery, pathHistory_frozen, min_self]
  congr! 4
  apply and_congr_right
  intro _
  exact forall_congr' (fun j => forall_congr' (fun hj => by rw [min_eq_left (Nat.le_of_lt hj)]))

theorem measurableSet_expandedFirstCellDiscovery_greedyPrefix {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) {Ω : Type*} (config : Ω → Configuration d)
    (start : Space d) (n : ℕ) :
    MeasurableSet[greedyPrefixInformation config start n]
      {ω | p.expandedFirstCellDiscovery law q (greedyPath (config ω).1 start) n} := by
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨{v : Path d | p.expandedFirstCellDiscovery law q v n},
    p.measurableSet_expandedFirstCellDiscovery law q n, ?_⟩
  ext ω
  exact p.expandedFirstCellDiscovery_frozen law q (greedyPath (config ω).1 start) n

def expandedFirstGoodCellDiscoveryBefore {d : ℕ} {Ω : Type*} (p : Parameters d)
    (config : Ω → Configuration d) (start : Space d) (law : FreshLaw d)
    (q : ℝ) (τ : Ω → ℕ∞) (s : ℕ) : Set Ω :=
  {ω | 1 ≤ s ∧ (s : ℕ∞) < τ ω ∧
    p.expandedFirstCellDiscovery law (ENNReal.ofReal q) (greedyPath (config ω).1 start) s}

def ExpandedFirstGoodCellConditionalAccessAt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : Parameters d) (μ : Measure Ω) (config : Ω → Configuration d)
    (start : Space d) (law : FreshLaw d) (q α : ℝ) (τ : Ω → ℕ∞) (s : ℕ) : Prop :=
  ∀ B : Set Ω, MeasurableSet[greedyPrefixInformation config start s] B →
    ENNReal.ofReal α * μ (B ∩ p.expandedFirstGoodCellDiscoveryBefore config start law q τ s) ≤
      μ (B ∩ p.expandedFirstGoodCellDiscoveryBefore config start law q τ s ∩
        {ω | (fun n => greedyPath (config ω).1 start (s + n)) ∈
          p.goodCellAccessEvent (sweptHistory (config ω).1 start s)})

end Capacity.Parameters
