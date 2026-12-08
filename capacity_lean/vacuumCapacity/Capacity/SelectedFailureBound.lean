import Capacity.NoiseRunRestart

/-! Sum conditional failure bounds over the finite fibres of a random time.
The time may be infinite, and its finiteness is not conditioned upon. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace Capacity

theorem selected_time_failure_le {Ξ : Type*} [MeasurableSpace Ξ]
    (M : Measure Ξ) (τ : Ξ → ℕ∞) (B : Set Ξ) (F : ℕ → Set Ξ) (q : ℝ≥0∞)
    (hB : ∀ n : ℕ, MeasurableSet (B ∩ {p | τ p = (n : ℕ∞)}))
    (hbound : ∀ n : ℕ, M ((B ∩ {p | τ p = (n : ℕ∞)}) ∩ F n) ≤
      q * M (B ∩ {p | τ p = (n : ℕ∞)})) :
    M {p | p ∈ B ∧ ∃ n : ℕ, τ p = (n : ℕ∞) ∧ p ∈ F n} ≤
      q * M (B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)}) := by
  let Q := fun n : ℕ => B ∩ {p | τ p = (n : ℕ∞)}
  have hdis : Pairwise (fun n m : ℕ => Disjoint (Q n) (Q m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro p hn hm
    apply hnm
    exact_mod_cast hn.2.symm.trans hm.2
  have hl : {p | p ∈ B ∧ ∃ n : ℕ, τ p = (n : ℕ∞) ∧ p ∈ F n} =
      ⋃ n, Q n ∩ F n := by
    ext p
    simp only [Q, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    tauto
  have hr : B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)} = ⋃ n, Q n := by
    ext p
    simp only [Q, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    tauto
  rw [hl, hr, measure_iUnion hdis hB]
  exact (measure_iUnion_le (fun n => Q n ∩ F n)).trans
    ((ENNReal.tsum_le_tsum hbound).trans_eq ENNReal.tsum_mul_left)

end Capacity
