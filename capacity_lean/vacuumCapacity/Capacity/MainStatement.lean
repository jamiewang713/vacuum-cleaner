import Capacity.Grid

/-!
# The main theorem's target statement

`MainEstimateAtScale` is a definition of the two conclusions, NOT a proved theorem or an axiom.
It retains the unconditional volume conclusion of the source: no admissibility event or extra
failure probability has been inserted. The eventual main theorem must prove this predicate for
the actual stopped Poisson history, with positive constants uniform over the scale parameters.
The user has accepted sufficiently large dimension as the intended range: an eventual
global theorem may quantify d>=D. This fixed-scale predicate remains meaningful in all
dimensions but imposes no obligation to prove the smaller-dimensional cases.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Capacity.Parameters

variable {d : ℕ} (p : Parameters d)

def capacityThreshold (C : ℝ) : ℝ :=
  C * p.r ^ 2 * p.L ^ ((d : ℝ) + (101 / 100 : ℝ)) * Real.log p.T ^ 6

def volumeExponent : ℝ := 1 - 2 / ((d : ℝ) - 2 * p.xi)

def localVolume (A : Set (Space d)) : ℝ := (volume (A ∩ p.localBall)).toReal

theorem localVolume_measure_lt_top (A : Set (Space d)) : volume (A ∩ p.localBall) < ∞ :=
  lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_ball_lt_top

theorem ofReal_localVolume (A : Set (Space d)) :
    ENNReal.ofReal (p.localVolume A) = volume (A ∩ p.localBall) :=
  ENNReal.ofReal_toReal (p.localVolume_measure_lt_top A).ne

/-- The exact pair of tail conclusions, with separate names for the three constants. -/
def MainEstimateAtScale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (law : FreshLaw d) (stoppedHistory : Ω → Set (Space d))
    (C cLower cTail : ℝ) : Prop :=
  0 < C ∧ 0 < cLower ∧ 0 < cTail ∧
  μ {ω | p.capacityThreshold C < (p.annularCapacity law (stoppedHistory ω)).toReal} ≤
    ENNReal.ofReal (Real.exp (-cTail * Real.log p.T ^ 3)) ∧
  μ {ω | 0 < p.localVolume (stoppedHistory ω) ∧
      p.capacityThreshold C < cLower * p.localVolume (stoppedHistory ω) ^ p.volumeExponent} ≤
    ENNReal.ofReal (Real.exp (-cTail * Real.log p.T ^ 3))

end Capacity.Parameters
