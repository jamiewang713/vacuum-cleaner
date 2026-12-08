import Capacity.BrownianMotionData
import Mathlib.Probability.ProductMeasure

/-! The explicitly external KMT input authorized for this formalization.

This is the bounded, centered, isotropic specialization of multivariate
KMT, in its Brownian formulation. C may depend on dimension, but not on
the law, truncation radius, number of summands, time step, or tail parameter.
The usual normalization by the coordinate standard deviation and Brownian
scaling are included in this interface. Only sums of independent endpoints
are approximated; there is no cleaner or whole-path estimate in the input.

Reference: Zaitsev, ESAIM Probability and Statistics 2 (1998), Theorem 1.3;
also Theorem 2 and Corollary 1 of arXiv:math/0304373. For a centered vector
bounded by R, the analytic parameter is O_d(R); scaling the normalized
statement gives the error C R (1 + log(K+1) + x) below.

`BoundedIsotropicKMT` is a proposition passed to theorems. It is neither
declared as an axiom nor silently supplied as an instance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Capacity

structure EndpointGaussianCoupling {d : ℕ} (ν : Measure (Space d)) where
  Ω : Type
  [measurableSpace : MeasurableSpace Ω]
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  X : Ω → Path d
  measurable_X : Measurable X
  endpoints_law : HasLaw X (Measure.infinitePi (fun _ : ℕ => ν)) μ
  B : ℝ≥0 → Ω → Space d
  brownian : StandardBrownianMotion B μ

attribute [instance] EndpointGaussianCoupling.measurableSpace

def EndpointGaussianCoupling.bad {d : ℕ} {ν : Measure (Space d)}
    (q : EndpointGaussianCoupling ν) (K m : ℕ) (σ e : ℝ) : Set q.Ω :=
  {ω | ∃ i ≤ K, e < dist (∑ j ∈ Finset.range i, q.X ω j) (σ • q.B (i * m) ω)}

/-- A standard external strong-approximation theorem, with the scalar
endpoint covariance σ² m. The output has no assertion about within-block
motion, truncation failures, or approximation of a dependent process. -/
def BoundedIsotropicKMT (d : ℕ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (K m : ℕ) (σ R x : ℝ),
    0 < K → 0 < m → 0 < σ → 0 < R → 0 ≤ x →
    (∀ᵐ y ∂ν, ‖y‖ ≤ R) →
    (∫ y, y ∂ν) = 0 →
    (∀ i j : Fin d, cov[fun y : Space d => y i, fun y : Space d => y j; ν] =
      if i = j then σ ^ 2 * m else 0) →
    ∃ q : EndpointGaussianCoupling ν,
      q.μ (q.bad K m σ (C * R * (1 + Real.log (K + 1 : ℕ) + x))) ≤
        ENNReal.ofReal (Real.exp (-x))

end Capacity
