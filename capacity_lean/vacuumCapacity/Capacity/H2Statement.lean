import Capacity.ThickenedRelaxation
import Capacity.RegionSpendingClock
import Mathlib.Data.ENat.Lattice

/-! The current fixed-cutoff H2 event and its fixed-scale probability estimate.
These are definitions, not assertions that the cleaner satisfies H2. H2Consistency proves
that this fixed-cutoff estimate cannot hold at all large scales even for the free walk.
A further correction to H2's tested range or threshold is required before using it as
a uniform model input. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

/-- The current spending count uses B(0,(1-10/d)R). -/
abbrev spendingCount {d : ℕ} (R : ℝ) (W : Path d) (n : ℕ) : ℕ :=
  deepSpendingCount R W n

/-- The current spending stop; infinity means the level is never reached. -/
abbrev spendingTime {d : ℕ} (R : ℝ) (W : Path d) : ℕ∞ :=
  deepSpendingTime R W

/-- The former depth-3 count, retained explicitly for historical statements. -/

def shallowSpendingCount {d : ℕ} (R : ℝ) (W : Path d) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter
    (fun s => W s ∈ ball 0 ((1 - 3 / (d : ℝ)) * R))).card

/-- Infinity is used when the spending level is never reached. -/
def shallowSpendingTime {d : ℕ} (R : ℝ) (W : Path d) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : R ^ 2 * Real.log R ^ 3 ≤ (shallowSpendingCount R W n : ℝ)), (n : ℕ∞)

theorem shallowSpendingTime_le_of_count {d : ℕ} {R : ℝ} {W : Path d} {n : ℕ}
    (h : R ^ 2 * Real.log R ^ 3 ≤ (shallowSpendingCount R W n : ℝ)) :
    shallowSpendingTime R W ≤ (n : ℕ∞) :=
  iInf_le_of_le n (iInf_le_of_le h le_rfl)

/-- H2 uses R = sqrt(T), distinct from the capacity convention R = sqrt(T)/2. -/
def H2GoodEvent {d : ℕ} {Ω : Type*} (T : ℝ) (W : Ω → Path d)
    (swept : Ω → ℕ → Set (Space d)) : Set Ω :=
  {ω | ∀ n : ℕ, (n : ℕ∞) ≤ shallowSpendingTime (Real.sqrt T) (W ω) →
    W ω n ∈ ball 0 ((1 - 3 / (d : ℝ)) * Real.sqrt T) →
    ThickLocallyRelaxed (swept ω n) (W ω n) (Real.sqrt T / d)}

def H2EstimateAtScale {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : ℝ) (W : Ω → Path d) (swept : Ω → ℕ → Set (Space d)) : Prop :=
  ENNReal.ofReal (1 - Real.exp (-(Real.log T ^ 2))) ≤ μ (H2GoodEvent T W swept)

theorem H2GoodEvent.fresh_volume_at {d : ℕ} (hd : 0 < d) {Ω : Type*}
    {T : ℝ} {W : Ω → Path d} {swept : Ω → ℕ → Set (Space d)}
    {ω : Ω} (hω : ω ∈ H2GoodEvent T W swept) {n : ℕ}
    (hstop : (n : ℕ∞) ≤ shallowSpendingTime (Real.sqrt T) (W ω))
    (hinside : W ω n ∈ ball 0 ((1 - 3 / (d : ℝ)) * Real.sqrt T))
    {ρ : ℝ} (hρ : inductionMinRadius d ≤ ρ) (hupper : ρ ≤ Real.sqrt T / d) :
    volume (ball (W ω n) ρ) / 2 ≤ volume (ball (W ω n) ρ \ swept ω n) :=
  (hω n hstop hinside).fresh_volume hd hρ hupper

/-- The fresh volume can be kept outside the entire retained thickening. -/
theorem H2GoodEvent.thickened_fresh_volume_at {d : ℕ} (hd : 0 < d) {Ω : Type*}
    {T : ℝ} {W : Ω → Path d} {swept : Ω → ℕ → Set (Space d)}
    {ω : Ω} (hω : ω ∈ H2GoodEvent T W swept) {n : ℕ}
    (hstop : (n : ℕ∞) ≤ shallowSpendingTime (Real.sqrt T) (W ω))
    (hinside : W ω n ∈ ball 0 ((1 - 3 / (d : ℝ)) * Real.sqrt T))
    {ρ : ℝ} (hρ : inductionMinRadius d ≤ ρ) (hupper : ρ ≤ Real.sqrt T / d) :
    volume (ball (W ω n) ρ) / 2 ≤
      volume (ball (W ω n) ρ \ cthickening (Real.sqrt d) (swept ω n)) :=
  (hω n hstop hinside).thickened_fresh_volume hd hρ hupper

end Capacity
