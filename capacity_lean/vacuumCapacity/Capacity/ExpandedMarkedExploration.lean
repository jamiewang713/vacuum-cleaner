import Capacity.ExpandedFirstVisitInformation
import Capacity.FiniteComparisonLaw

/-! A precise mark for the intended Poisson-volume argument. Eligibility is
tested against the prefix with the candidate endpoint appended, so swept volume
and escape weight include the current reveal. No compensator identity or
Poisson concentration estimate is assumed by these definitions or results. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Parameters

def expandedDiscoveryMark {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (n : ℕ) (v : Path d) (z : Space d) : Prop :=
  p.expandedFirstCellDiscovery law q (appendFrozen n v z) (n + 1)

theorem measurableSet_expandedDiscoveryMark {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) (n : ℕ) :
    MeasurableSet {vz : Path d × Space d | p.expandedDiscoveryMark law q n vz.1 vz.2} :=
  (p.measurableSet_expandedFirstCellDiscovery law q (n + 1)).preimage (measurable_appendFrozen n)

/-- The mark at the actual next point is exactly the completed first-visit event.
This equality does not itself prove a Poisson compensator formula. -/
theorem expandedDiscoveryMark_actual_iff {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) (start : Space d) (n : ℕ) (config : Configuration d) :
    p.expandedDiscoveryMark law q n (greedyPrefix start n config)
      (greedyPath config.1 start (n + 1)) ↔
        p.expandedFirstCellDiscovery law q (greedyPath config.1 start) (n + 1) := by
  unfold expandedDiscoveryMark
  rw [appendFrozen_greedyPrefix]
  exact p.expandedFirstCellDiscovery_frozen law q (greedyPath config.1 start) (n + 1)

/-- Newly exposed marked volume in one step. The hypothetical endpoint x in
the mark makes its radius dependence explicit before the actual next point is
known. Previously swept volume is excluded. -/
def expandedMarkedSweep {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (n : ℕ) (v : Path d) (z : Space d) : Set (Space d) :=
  {x | x ∈ ball (v n) (dist (v n) z) ∧ x ∉ closure (pathHistory v n) ∧
    p.expandedDiscoveryMark law q n v x}

set_option maxHeartbeats 800000 in
theorem measurableSet_expandedMarkedSweep {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) (n : ℕ) :
    MeasurableSet {a : (Path d × Space d) × Space d |
      a.2 ∈ p.expandedMarkedSweep law q n a.1.1 a.1.2} := by
  simp only [expandedMarkedSweep, Set.ofPred_and, mem_ball,
    mem_closure_iff_infEDist_zero]
  have hcenter : Measurable (fun a : (Path d × Space d) × Space d => a.1.1 n) :=
    (measurable_pi_apply n).comp (measurable_fst.comp measurable_fst)
  have hdist : MeasurableSet {a : (Path d × Space d) × Space d |
      dist a.2 (a.1.1 n) < dist (a.1.1 n) a.1.2} :=
    measurableSet_lt (measurable_snd.dist hcenter)
      (hcenter.dist (measurable_snd.comp measurable_fst))
  have hhistory : Measurable (fun a : (Path d × Space d) × Space d =>
      infEDist a.2 (pathHistory a.1.1 n)) :=
    (continuous_infEDist_pathHistory n).measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact hdist.inter ((measurableSet_eq_fun hhistory measurable_const).compl.inter
    ((p.measurableSet_expandedDiscoveryMark law q n).preimage
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

theorem measurable_expandedMarkedSweep_volume {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) (n : ℕ) :
    Measurable (fun a : Path d × Space d => volume (p.expandedMarkedSweep law q n a.1 a.2)) :=
  measurable_measure_prodMk_left (p.measurableSet_expandedMarkedSweep law q n)

theorem expandedMarkedSweep_volume_lt_top {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) (n : ℕ) (v : Path d) (z : Space d) :
    volume (p.expandedMarkedSweep law q n v z) < ∞ :=
  ((isBounded_ball : Bornology.IsBounded (ball (v n) (dist (v n) z))).subset
    (fun _ hx => hx.1)).measure_lt_top

end Capacity.Parameters
