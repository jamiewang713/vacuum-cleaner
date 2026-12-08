import Capacity.Definitions
import Mathlib.Tactic

/-!
# Deterministic last-exit facts

This file makes no no-overshoot, transience, or route assumption. The horizon restriction in
`no_return_after_lastExitWithin` is necessary and is retained in its conclusion.
-/

noncomputable section

open MeasureTheory Set

namespace Capacity

theorem lastExitWithin_pos {X : Type*} (v : ℕ → X) (E : Set X) (H : ℕ) :
    0 < lastExitWithin v E H := by
  unfold lastExitWithin
  omega

theorem lastExitWithin_le {X : Type*} (v : ℕ → X) (E : Set X) (H : ℕ) :
    lastExitWithin v E H ≤ H + 1 := by
  classical
  have hs : ((Finset.range (H + 1)).filter (fun n => v n ∈ E)).sup id ≤ H := by
    apply Finset.sup_le
    intro n hn
    have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    simp only [id_eq]
    omega
  unfold lastExitWithin
  omega

theorem visit_lt_lastExitWithin {X : Type*} {v : ℕ → X} {E : Set X} {H n : ℕ}
    (hn : n ≤ H) (hv : v n ∈ E) : n < lastExitWithin v E H := by
  classical
  have hmem : n ∈ (Finset.range (H + 1)).filter (fun j => v j ∈ E) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv⟩
  have hs := Finset.le_sup (f := id) hmem
  simp only [id_eq] at hs
  unfold lastExitWithin
  omega

theorem no_return_after_lastExitWithin {X : Type*} {v : ℕ → X} {E : Set X} {H n : ℕ}
    (hn : lastExitWithin v E H ≤ n) (hH : n ≤ H) : v n ∉ E := by
  intro hv
  have := visit_lt_lastExitWithin hH hv
  omega

theorem lastExitWithin_predecessor_mem {X : Type*} {v : ℕ → X} {E : Set X} {H : ℕ}
    (h0 : v 0 ∈ E) : v (lastExitWithin v E H - 1) ∈ E := by
  classical
  let S := (Finset.range (H + 1)).filter (fun j => v j ∈ E)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, h0⟩⟩
  obtain ⟨n, hn, heq⟩ := Finset.sup_mem_of_nonempty (f := id) hS
  have hv : v n ∈ E := (Finset.mem_filter.mp hn).2
  have hindex : lastExitWithin v E H - 1 = n := by
    simp only [lastExitWithin, Nat.add_sub_cancel_left]
    exact heq.symm
  simpa only [hindex] using hv

theorem lastExitWithin_le_of_no_late_visits {X : Type*} (v : ℕ → X) (E : Set X)
    (H c : ℕ) (hc : 0 < c) (hno : ∀ n : ℕ, c ≤ n → n ≤ H → v n ∉ E) :
    lastExitWithin v E H ≤ c := by
  classical
  have hs : ((Finset.range (H + 1)).filter (fun n => v n ∈ E)).sup id ≤ c - 1 := by
    apply Finset.sup_le
    intro n hn
    have hparts := Finset.mem_filter.mp hn
    have hnH : n ≤ H := by have := Finset.mem_range.mp hparts.1; omega
    have hnc : n < c := by
      by_contra h
      exact hno n (by omega) hnH hparts.2
    simp only [id_eq]
    omega
  unfold lastExitWithin
  omega

theorem lastExitWithin_le_iff {X : Type*} (v : ℕ → X) (E : Set X) (H c : ℕ) :
    lastExitWithin v E H ≤ c ↔ 0 < c ∧ ∀ n : ℕ, c ≤ n → n ≤ H → v n ∉ E := by
  constructor
  · intro h
    exact ⟨(lastExitWithin_pos v E H).trans_le h,
      fun _ hn hH => no_return_after_lastExitWithin (h.trans hn) hH⟩
  · rintro ⟨hc, hno⟩
    exact lastExitWithin_le_of_no_late_visits v E H c hc hno

/-- A finite last exit is a measurable path functional. This does not make it a stopping time. -/
theorem measurable_lastExitWithin {X : Type*} [MeasurableSpace X]
    {E : Set X} (hE : MeasurableSet E) (H : ℕ) :
    Measurable (fun v : ℕ → X => lastExitWithin v E H) := by
  apply measurable_of_Iic
  intro c
  change MeasurableSet {v : ℕ → X | lastExitWithin v E H ≤ c}
  simp_rw [lastExitWithin_le_iff]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter (fun n : ℕ =>
    MeasurableSet.iInter (fun _ : c ≤ n => MeasurableSet.iInter (fun _ : n ≤ H =>
      (hE.preimage (measurable_pi_apply n)).compl))))

theorem measurable_lastExitWithin_endpoint {X : Type*} [MeasurableSpace X]
    {E : Set X} (hE : MeasurableSet E) (H : ℕ) :
    Measurable (fun v : ℕ → X => v (lastExitWithin v E H)) := by
  intro B hB
  have heq : (fun v : ℕ → X => v (lastExitWithin v E H)) ⁻¹' B =
      ⋃ n : ℕ, {v : ℕ → X | lastExitWithin v E H = n} ∩ {v : ℕ → X | v n ∈ B} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun hv => ⟨lastExitWithin v E H, rfl, hv⟩
    · rintro ⟨n, hn, hv⟩
      simpa only [hn] using hv
  rw [heq]
  exact MeasurableSet.iUnion (fun n =>
    (measurableSet_eq_fun (measurable_lastExitWithin hE H) measurable_const).inter
      (hB.preimage (measurable_pi_apply n)))

end Capacity
