import Capacity.DemonPoissonRestart

/-! Measure identities for replacing a deterministic restart time by a
past-selected finite time. The value infinity is allowed and excluded from
the event. These lemmas are measure-theoretic reductions, not model axioms. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity

theorem joint_law_inter_past_event
    {Ξ Ω O A : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    [MeasurableSpace O] [MeasurableSpace A]
    (M : Measure Ξ) (μ : Measure Ω) (ρ : Measure A) [SFinite ρ]
    {o : Ξ → O} (ho : Measurable o) {f : Ξ × Ω → A} (hf : Measurable f)
    (hlaw : (M.prod μ).map (fun p => (o p.1, f p)) = (M.map o).prod ρ)
    {B : Set Ξ} (hB : MeasurableSet[MeasurableSpace.comap o inferInstance] B)
    {C : Set A} (hC : MeasurableSet C) :
    (M.prod μ) {p | f p ∈ C ∧ p.1 ∈ B} = M B * ρ C := by
  obtain ⟨P, hP, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have h := congrArg (fun m : Measure (O × A) => m (P ×ˢ C)) hlaw
  have hpair : Measurable (fun p : Ξ × Ω => (o p.1, f p)) :=
    (ho.comp measurable_fst).prodMk hf
  rw [Measure.map_apply hpair (hP.prod hC),
    Measure.prod_prod, Measure.map_apply ho hP] at h
  simpa only [Set.preimage, mem_prod, mem_ofPred_eq, and_comm] using h

theorem selected_time_measure_of_fibre_factorization
    {Ξ Ω A : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace A]
    (M : Measure Ξ) (μ : Measure Ω) (ρ : Measure A)
    (f : ℕ → Ξ × Ω → A) (hf : ∀ n, Measurable (f n))
    (τ : Ξ → ℕ∞) (B : Set Ξ) (C : Set A) (hC : MeasurableSet C)
    (hB : ∀ n : ℕ, MeasurableSet (B ∩ {p | τ p = (n : ℕ∞)}))
    (hfactor : ∀ n : ℕ, (M.prod μ)
      {p | f n p ∈ C ∧ p.1 ∈ B ∧ τ p.1 = (n : ℕ∞)} =
        M (B ∩ {p | τ p = (n : ℕ∞)}) * ρ C) :
    (M.prod μ) {p | p.1 ∈ B ∧ ∃ n : ℕ, τ p.1 = (n : ℕ∞) ∧ f n p ∈ C} =
      M (B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)}) * ρ C := by
  let Q : ℕ → Set Ξ := fun n => B ∩ {p | τ p = (n : ℕ∞)}
  let L : ℕ → Set (Ξ × Ω) := fun n => {p | f n p ∈ C} ∩ (Prod.fst ⁻¹' Q n)
  have hL (n : ℕ) : MeasurableSet (L n) :=
    (hC.preimage (hf n)).inter ((hB n).preimage measurable_fst)
  have hQdj : Pairwise (fun n m : ℕ => Disjoint (Q n) (Q m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro p hn hm
    apply hnm
    exact_mod_cast hn.2.symm.trans hm.2
  have hLdj : Pairwise (fun n m : ℕ => Disjoint (L n) (L m)) := by
    intro n m hnm
    exact Set.disjoint_left.mpr (fun p hn hm => Set.disjoint_left.mp (hQdj hnm) hn.2 hm.2)
  have hl : {p : Ξ × Ω | p.1 ∈ B ∧
      ∃ n : ℕ, τ p.1 = (n : ℕ∞) ∧ f n p ∈ C} = ⋃ n, L n := by
    ext p
    simp only [L, Q, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_iUnion]
    tauto
  have hr : B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)} = ⋃ n, Q n := by
    ext p
    simp only [Q, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    tauto
  rw [hl, hr, measure_iUnion hLdj hL, measure_iUnion hQdj hB]
  calc
    _ = ∑' n : ℕ, M (Q n) * ρ C := tsum_congr hfactor
    _ = _ := ENNReal.tsum_mul_right

end Capacity
