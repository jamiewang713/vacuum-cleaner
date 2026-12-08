import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The annular capacity in `capacity_final.tex`

These are definitions, not stochastic assumptions. The generic buffer parameter `a`
is specialized to L/(5d) by `Parameters.withCapacityBuffer` in `BufferChoice.lean`.
The generic definitions do not assert scale inequalities. Closed grid cells are retained exactly as in
the manuscript. Extended distances give the correct empty-obstacle convention.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Path (d : ℕ) := ℕ → Space d
abbrev GridIndex (d : ℕ) := Fin d → ℤ

/-- Generic parameters; the manuscript uses the specialization `withCapacityBuffer`. -/
structure Parameters (d : ℕ) where
  T : ℝ
  r : ℝ
  a : ℝ
  x : Space d

namespace Parameters

variable {d : ℕ}

def xi (_p : Parameters d) : ℝ := 1 / (100 * (d : ℝ))
def R (p : Parameters d) : ℝ := Real.sqrt p.T / 2
def L (p : Parameters d) : ℝ := p.r ^ (1 / (2 * (d : ℝ)))
def delta (p : Parameters d) : ℝ := p.L / (100 * (d : ℝ) ^ (3 / 2 : ℝ))
def localBall (p : Parameters d) : Set (Space d) := Metric.ball p.x p.r
def enlargedBall (p : Parameters d) : Set (Space d) := Metric.ball p.x (3 * p.r)
def innerBall (p : Parameters d) : Set (Space d) :=
  Metric.ball 0 ((1 - 4 / (d : ℝ)) * p.R)

def gridCenter (p : Parameters d) (k : GridIndex d) : Space d :=
  WithLp.toLp 2 (fun i => p.delta * (k i : ℝ))

def cell (p : Parameters d) (k : GridIndex d) : Set (Space d) :=
  {z | ∀ i, |z i - p.gridCenter k i| ≤ p.delta / 2}

def obstacle (p : Parameters d) (A : Set (Space d)) : Set (Space d) :=
  Metric.cthickening (p.L - p.a) A

def annularUsable (p : Parameters d) (A : Set (Space d)) (k : GridIndex d) : Prop :=
  (∃ z ∈ p.cell k,
    ENNReal.ofReal ((1 - 1 / (d : ℝ)) * p.L) ≤ infEDist z A ∧
    infEDist z A ≤ ENNReal.ofReal p.L) ∧
  (p.cell k ∩ Metric.ball p.x (2 * p.r)).Nonempty

/-- All time windows are inequalities on integer times, exactly as in the source. -/
def escapeEvent (p : Parameters d) (E : Set (Space d)) : Set (Path d) :=
  {v |
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * p.R ^ 2 → v n ∉ E) ∧
    (∀ n : ℕ, p.r ^ 2 / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * p.R ^ 2 →
      ENNReal.ofReal ((n : ℝ) ^ (4 * p.xi)) < infEDist (v n) E) ∧
    (∀ n : ℕ, 40 * p.r ^ 2 ≤ (n : ℝ) → (n : ℝ) ≤ 2 * p.R ^ 2 →
      v n ∉ p.enlargedBall) ∧
    (∀ n : ℕ, p.R ^ 2 ≤ (n : ℝ) → (n : ℝ) ≤ 2 * p.R ^ 2 →
      v n ∈ p.innerBall)}

/-- A family of fresh path measures. No transition or coupling estimate is built into it. -/
abbrev FreshLaw (d : ℕ) := Space d → Measure (Path d)

def escapeWeight (p : Parameters d) (law : FreshLaw d)
    (A : Set (Space d)) (k : GridIndex d) : ℝ≥0∞ :=
  ⨆ z ∈ p.cell k, law z (p.escapeEvent (p.obstacle A))

def annularCapacity (p : Parameters d) (law : FreshLaw d) (A : Set (Space d)) : ℝ≥0∞ :=
  by
    classical
    exact ENNReal.ofReal (p.delta ^ d) *
      ∑' k : GridIndex d, if p.annularUsable A k then p.escapeWeight law A k else 0

def usableLevel (p : Parameters d) (law : FreshLaw d)
    (A : Set (Space d)) (q : ℝ≥0∞) : Set (GridIndex d) :=
  {k | p.annularUsable A k ∧ q ≤ p.escapeWeight law A k}

def preEscapable (p : Parameters d) (law : FreshLaw d)
    (A : Set (Space d)) (q : ℝ≥0∞) : Set (GridIndex d) :=
  {k | (p.cell k ∩ Metric.ball p.x (2 * p.r)).Nonempty ∧
    volume (Metric.ball (p.gridCenter k) p.L ∩ A) ≤ 1 / 4 ∧
    q ≤ p.escapeWeight law A k}

/-- The source's stated scale restrictions, without adding the inequalities its proofs use. -/
def AdmissibleScales (p : Parameters d) : Prop :=
  3 < d ∧ Real.exp ((d : ℝ) ^ 3) < p.T ∧
    Real.exp ((d : ℝ) ^ 2) ≤ p.r ∧ p.r ≤ p.R / d ∧
    p.x ∈ Metric.ball 0 ((1 - 1 / (d : ℝ)) * p.R)

end Parameters

/-- The historical large-radius heaviness used by the existing capacity comparison.
The September draft uses `Draft.HeavyIn` below. -/
def HeavyIn {d : ℕ} (h : ℝ → ℝ≥0∞) (A : Set (Space d)) (z : Space d) (ρ : ℝ) : Prop :=
  h ρ ≤ volume (Metric.cthickening (Real.sqrt d) A ∩ Metric.ball z ρ)

namespace Draft

/-- Heavy balls as in `vacuum_draft_928.tex`, including the tested-radius cutoff.
The constant `c_h` is the draft's positive dimension-independent constant. -/
def HeavyIn {d : ℕ} (c_h : ℝ) (A : Set (Space d)) (z : Space d) (ρ : ℝ) : Prop :=
  (1 / 5 : ℝ) * Real.sqrt d ≤ ρ ∧
    (if ρ ≤ (3 / 10 : ℝ) * Real.sqrt d then
      ENNReal.ofReal (Real.exp (-c_h * (d : ℝ)))
    else
      ENNReal.ofReal (Real.sqrt ((volume (Metric.ball (0 : Space d) ρ)).toReal))) ≤
      volume (Metric.cthickening (Real.sqrt d / 10 ^ 10) A ∩ Metric.ball z ρ)

end Draft

/-- A finite last-exit index; its finiteness is definitional, not a transience assumption.
The correctness lemmas record the nonempty-visit condition explicitly. -/
def lastExitWithin {X : Type*} (v : ℕ → X) (E : Set X) (H : ℕ) : ℕ :=
  by
    classical
    exact 1 + ((Finset.range (H + 1)).filter (fun n => v n ∈ E)).sup id

end Capacity
