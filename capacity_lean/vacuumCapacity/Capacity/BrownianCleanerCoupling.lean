import Capacity.BrownianRadialEntrance
import Capacity.AnnularLadder

/-! The stated Brownian comparison, as an explicit hypothesis only.
A witness uses an arbitrary probability space carrying both processes.
No coupling is asserted for the Poisson model, and no Brownian access
probability is included among the witness fields. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace Capacity

universe u

/-- Data on a common probability space for the stated Brownian comparison.
B is standard centered Brownian motion; start+sigma*B has covariance sigma^2 I.
The path-law, Gaussian, and continuity fields spell out the given coupling,
without adding independence or a conditional error estimate. -/
structure BrownianCleanerCoupling {d : ℕ} (law : Parameters.FreshLaw d)
    (start : Space d) where
  Ω : Type u
  [measurableSpace : MeasurableSpace Ω]
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  W : Ω → Path d
  actual_law : HasLaw W (law start) μ
  B : ℝ≥0 → Ω → Space d
  brownian_measurable : ∀ t, Measurable (B t)
  gaussian : IsGaussianProcess B μ
  mean : ∀ t, (∫ ω, B t ω ∂μ) = 0
  covariance : ∀ i j s t, cov[fun ω ↦ B s ω i, fun ω ↦ B t ω j; μ] =
    if i = j then (min s t : ℝ≥0) else 0
  continuous_paths : ∀ᵐ ω ∂μ, Continuous (fun t ↦ B t ω)
  σ : ℝ
  sigma_pos : 0 < σ

attribute [instance] BrownianCleanerCoupling.measurableSpace

/-- The actual discrepancy event, evaluated at integer cleaner times. -/
def BrownianCleanerCoupling.bad {d : ℕ} {law : Parameters.FreshLaw d} {start : Space d}
    (w : BrownianCleanerCoupling.{u} law start) (H : ℕ) (error : ℕ → ℝ) : Set w.Ω :=
  {ω | ∃ s : ℕ, s ≤ H ∧ error s < dist (w.W ω s) (start + w.σ • w.B s ω)}

/-- The manuscript's time-dependent Brownian comparison on a finite horizon.
Only integer base times are needed for Lemma 5. The variance bounds, error
profile, and unconditional tail are explicit; this predicate is never an axiom
or an instance asserting that the original model satisfies the comparison. -/
def BrownianCleanerEstimate {d : ℕ} (law : Parameters.FreshLaw d)
    (H : ℕ) (ξ C c varianceLo varianceHi : ℝ) : Prop :=
  ∀ (start : Space d) (a : ℕ), 1 ≤ a → a ≤ H →
    ∃ w : BrownianCleanerCoupling.{u} law start,
      varianceLo ≤ w.σ ^ 2 ∧ w.σ ^ 2 ≤ varianceHi ∧
      w.μ (w.bad H (fun s ↦ ((a : ℝ) + s) ^ (1 / 3 + 5 * ξ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.log (a : ℝ) ^ 2))

end Capacity
