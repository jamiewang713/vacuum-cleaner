import Capacity.Definitions
import Mathlib.Data.ENat.Lattice
import Mathlib.MeasureTheory.Constructions.Pi

/-! Occupation clocks with an explicit counting region and level. Shrinking
the region delays the clock; bounds for an earlier clock cannot be reused
without a new occupation argument. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity

def regionSpendingCount {X : Type*} (E : Set X) (W : ℕ → X) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => W k ∈ E)).card

def regionSpendingTime {X : Type*} (level : ℝ) (E : Set X) (W : ℕ → X) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : level ≤ (regionSpendingCount E W n : ℝ)), (n : ℕ∞)

theorem regionSpendingTime_le_of_count {X : Type*} {level : ℝ} {E : Set X}
    {W : ℕ → X} {n : ℕ} (h : level ≤ (regionSpendingCount E W n : ℝ)) :
    regionSpendingTime level E W ≤ (n : ℕ∞) :=
  iInf_le_of_le n (iInf_le_of_le h le_rfl)

theorem regionSpendingCount_le_succ {X : Type*} (E : Set X) (W : ℕ → X) (n : ℕ) :
    regionSpendingCount E W n ≤ n + 1 :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem regionSpendingCount_mono_time {X : Type*} (E : Set X) (W : ℕ → X) :
    Monotone (regionSpendingCount E W) := by
  intro n m hnm
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono (Nat.add_le_add_right hnm 1)))

theorem regionSpendingCount_mono_region {X : Type*} {E F : Set X} (hEF : E ⊆ F)
    (W : ℕ → X) (n : ℕ) : regionSpendingCount E W n ≤ regionSpendingCount F W n := by
  apply Finset.card_le_card
  intro k hk
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hEF (Finset.mem_filter.mp hk).2⟩

theorem le_regionSpendingTime_iff {X : Type*} (level : ℝ) (E : Set X)
    (W : ℕ → X) (m : ℕ) :
    (m : ℕ∞) ≤ regionSpendingTime level E W ↔
      ∀ k < m, (regionSpendingCount E W k : ℝ) < level := by
  constructor
  · intro h k hk
    by_contra hc
    have hn := h.trans (regionSpendingTime_le_of_count (le_of_not_gt hc))
    have : m ≤ k := by exact_mod_cast hn
    omega
  · intro h
    apply le_iInf
    intro k
    apply le_iInf
    intro hk
    have : m ≤ k := by
      by_contra hmk
      exact (not_lt_of_ge hk) (h k (by omega))
    exact_mod_cast this

theorem lt_regionSpendingTime_iff_count {X : Type*} (level : ℝ) (E : Set X)
    (W : ℕ → X) (n : ℕ) :
    (n : ℕ∞) < regionSpendingTime level E W ↔
      (regionSpendingCount E W n : ℝ) < level := by
  constructor
  · intro h
    by_contra hc
    exact (not_le_of_gt h) (regionSpendingTime_le_of_count (le_of_not_gt hc))
  · intro h
    have hs : ((n + 1 : ℕ) : ℕ∞) ≤ regionSpendingTime level E W := by
      apply (le_regionSpendingTime_iff level E W (n + 1)).mpr
      intro k hk
      exact lt_of_le_of_lt
        (by exact_mod_cast regionSpendingCount_mono_time E W (show k ≤ n by omega)) h
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hs

theorem regionSpendingTime_antitone_region {X : Type*} {E F : Set X} (hEF : E ⊆ F)
    (level : ℝ) (W : ℕ → X) : regionSpendingTime level F W ≤ regionSpendingTime level E W := by
  apply le_iInf
  intro n
  apply le_iInf
  intro hn
  exact regionSpendingTime_le_of_count
    (hn.trans (by exact_mod_cast regionSpendingCount_mono_region hEF W n))

theorem le_regionSpendingTime_of_level {X : Type*} (level : ℝ) (E : Set X)
    (W : ℕ → X) (m : ℕ) (h : (m : ℝ) < level) :
    (m : ℕ∞) ≤ regionSpendingTime level E W := by
  apply (le_regionSpendingTime_iff level E W m).mpr
  intro k hk
  exact lt_of_le_of_lt
    (by exact_mod_cast (regionSpendingCount_le_succ E W k).trans (by omega : k + 1 ≤ m)) h

theorem measurable_regionSpendingCount {X : Type*} [MeasurableSpace X]
    {E : Set X} (hE : MeasurableSet E) (n : ℕ) :
    Measurable (fun W : ℕ → X => regionSpendingCount E W n) := by
  simp only [regionSpendingCount, Finset.card_filter]
  exact Finset.measurable_sum _ (fun k _ => measurable_const.ite
    (hE.preimage (measurable_pi_apply k)) measurable_const)

theorem measurableSet_le_regionSpendingTime {X : Type*} [MeasurableSpace X]
    (level : ℝ) {E : Set X} (hE : MeasurableSet E) (m : ℕ) :
    MeasurableSet {W : ℕ → X | (m : ℕ∞) ≤ regionSpendingTime level E W} := by
  simp only [le_regionSpendingTime_iff, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_lt ((measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
    (measurable_regionSpendingCount hE k)) measurable_const

/-- The requested spending radius, independently of the region where H2 tests start. -/
def spendingRadius (d : ℕ) (R : ℝ) : ℝ := (1 - 10 / (d : ℝ)) * R

def deepSpendingCount {d : ℕ} (R : ℝ) (W : Path d) (n : ℕ) : ℕ :=
  regionSpendingCount (ball 0 (spendingRadius d R)) W n

def deepSpendingTime {d : ℕ} (R : ℝ) (W : Path d) : ℕ∞ :=
  regionSpendingTime (R ^ 2 * Real.log R ^ 3) (ball 0 (spendingRadius d R)) W

theorem lt_deepSpendingTime_iff_count {d : ℕ} (R : ℝ) (W : Path d) (n : ℕ) :
    (n : ℕ∞) < deepSpendingTime R W ↔
      (deepSpendingCount R W n : ℝ) < R ^ 2 * Real.log R ^ 3 :=
  lt_regionSpendingTime_iff_count _ _ _ _

theorem measurableSet_le_deepSpendingTime {d : ℕ} (R : ℝ) (m : ℕ) :
    MeasurableSet {W : Path d | (m : ℕ∞) ≤ deepSpendingTime R W} :=
  measurableSet_le_regionSpendingTime _ isOpen_ball.measurableSet _

end Capacity
