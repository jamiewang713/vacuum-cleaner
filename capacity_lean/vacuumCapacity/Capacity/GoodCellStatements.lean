import Capacity.GoodCellLocalExclusion
import Capacity.CellDiscoveryInformation
import Capacity.AnnularEntranceTime

/-! Lemma 5's conclusion and the legacy any-discovery access target.
Lemma5.lean proves the entrance conclusion under two explicit comparisons.
Lemma6.lean proves the first-visit correction defined in FirstVisitInformation,
under the same comparisons and a corrected L cutoff. The broader any-discovery
target below remains unproved. These definitions are not model assumptions.
The success event uses the smaller local exclusion ball and delayed gap. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity

/-- Superseded L^2-time event, retained only to state its proved obstruction. -/
def originalAnnularEntranceEvent {d : ℕ} (L : ℝ) (F : Set (Space d)) : Set (Path d) :=
  {v | (∀ n : ℕ, 1 ≤ n → n ≤ ⌈L ^ 2⌉₊ → v n ∈ ball 0 L ∧ v n ∉ F) ∧
    v ⌈L ^ 2⌉₊ ∈ ball 0 ((1 - 1 / (d : ℝ)) * L)}

/-- Corrected target: an inward boundary layer of width L/d takes time (L/d)^2. -/
def annularEntranceEvent {d : ℕ} (L : ℝ) (F : Set (Space d)) : Set (Path d) :=
  {v | (∀ n : ℕ, 1 ≤ n → n ≤ annularEntranceTime d L →
      v n ∈ ball 0 L ∧ v n ∉ F) ∧
    v (annularEntranceTime d L) ∈ ball 0 ((1 - 1 / (d : ℝ)) * L)}

/-- The corrected fixed-scale conclusion of Lemma 5, proved by
`lemma5_conditional` in Lemma5.lean for sufficiently large d, L>=exp(d/2),
and ceil((L/d)^2)<=2R^2, under the stated Brownian comparison and expressly
strengthened concatenation. The earlier claim for every fixed d>10 is
outside the chosen scope. -/
def AnnularEntranceAtScale {d : ℕ} (law : Parameters.FreshLaw d) (K L : ℝ) : Prop :=
  ∀ z ∈ ball (0 : Space d) L \ ball 0 (L - K * Real.sqrt d),
    ∀ F : Set (Space d), MeasurableSet F →
      F ⊆ ball 0 L \ ball 0 (L - K * Real.sqrt d) → volume F ≤ 1 / 4 →
        ENNReal.ofReal (L ^ (-(101 / 100 : ℝ))) ≤ law z (annularEntranceEvent L F)

namespace Parameters

def goodCellAccessEvent {d : ℕ} (p : Parameters d) (A : Set (Space d)) : Set (Path d) :=
  {v | (∀ n : ℕ, 1 ≤ n → n ≤ ⌊2 * p.R ^ 2⌋₊ → v n ∉ A) ∧
    countingSuccess v p.countingLocalBall (ball 0 ((1 - 3 / (d : ℝ)) * p.R))
      ⌈41 * p.r ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊ 0}

/-- The active event includes the before-stopping-time restriction and excludes
the initial position, which is not a positive-time Poisson discovery. -/
def goodCellDiscoveryBefore {d : ℕ} {Ω : Type*} (p : Parameters d)
    (config : Ω → Configuration d) (start : Space d) (law : FreshLaw d)
    (q : ℝ) (τ : Ω → ℕ∞) (s : ℕ) : Set Ω :=
  {ω | 1 ≤ s ∧ (s : ℕ∞) < τ ω ∧
    p.cellDiscovery law (ENNReal.ofReal q) (greedyPath (config ω).1 start) s}

/-- Legacy any-discovery conditional target. The proved first-visit correction
is `FirstGoodCellConditionalAccessAt`; no theorem asserts this broader predicate. -/
def GoodCellConditionalAccessAt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : Parameters d) (μ : Measure Ω) (config : Ω → Configuration d)
    (start : Space d) (law : FreshLaw d) (q c : ℝ) (τ : Ω → ℕ∞) (s : ℕ) : Prop :=
  ∀ B : Set Ω, MeasurableSet[greedyPrefixInformation config start s] B →
    ENNReal.ofReal (c * q * p.L ^ (-(101 / 100 : ℝ))) *
        μ (B ∩ p.goodCellDiscoveryBefore config start law q τ s) ≤
      μ (B ∩ p.goodCellDiscoveryBefore config start law q τ s ∩
        {ω | (fun n => greedyPath (config ω).1 start (s + n)) ∈
          p.goodCellAccessEvent (sweptHistory (config ω).1 start s)})

end Parameters
end Capacity
