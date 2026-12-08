import Paper62.ProtectedOneQuery
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Measurable spaces and the legal-action graph of the finite-horizon
protected game. These are inputs to optimization over local strategies. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical

namespace Capacity.Paper62

private theorem outcome_borel (d : ℕ) : BorelSpace (QueryOutcome d) := by
  constructor
  apply le_antisymm
  · intro s hs
    obtain ⟨hl,hr⟩ := measurableSet_sum_iff.mp hs
    let : MeasurableSpace (Space d ⊕ Unit) := borel _
    let : BorelSpace (Space d ⊕ Unit) := ⟨rfl⟩
    have e : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      ext w
      cases w with
      | inl w => simp
      | inr u =>
        constructor
        · intro hw
          exact Or.inr ⟨u,hw,rfl⟩
        · rintro (⟨_,_,he⟩ | ⟨v,hv,he⟩)
          · cases he
          · exact he ▸ hv
    rw [e]
    exact (Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.mpr hl).union
      (Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.mpr hr)
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    exact measurableSet_sum_iff.mpr ⟨(isOpen_sum_iff.mp hs).1.measurableSet,(isOpen_sum_iff.mp hs).2.measurableSet⟩

instance ProtectedQuery.standardBorelSpace (d : ℕ) : StandardBorelSpace (ProtectedQuery d) := by
  let := outcome_borel d
  let X := Space d × ℝ≥0 × QueryOutcome d
  let e : ProtectedQuery d ≃ X := {
    toFun := fun q => (q.center,q.radius,q.outcome)
    invFun := fun p => ⟨p.1,p.2.1,p.2.2.elim some (fun _ => none)⟩
    left_inv := by rintro ⟨c,r,w⟩; cases w <;> rfl
    right_inv := by rintro ⟨c,r,w⟩; cases w with
                    | inl _ => rfl
                    | inr u => cases u; rfl }
  let t : TopologicalSpace (ProtectedQuery d) := TopologicalSpace.induced e inferInstance
  refine ⟨t,⟨?_,e.polishSpace_induced⟩⟩
  constructor
  change MeasurableSpace.comap e inferInstance = @borel _ (TopologicalSpace.induced e _)
  rw [borel_comap,BorelSpace.measurable_eq (α := X)]

/-- The set of legal center/cutoff pairs is Borel. Closedness of
the exterior permits a compact exhaustion in both spatial variables. -/
theorem measurableSet_protected_action {d : ℕ} {D : Set (Space d)} (hD : IsOpen D) :
    MeasurableSet {a : Space d × ℝ≥0 | (a.2:ℝ) ∈ feasibleQueryRadii D a.1} := by
  let f (p : Space d × Space d) := (p.1,nndist p.1 p.2)
  have mf : Continuous f := continuous_fst.prodMk (continuous_fst.nndist continuous_snd)
  let C (n : ℕ) := (closedBall (0 : Space d) (n:ℝ)) ×ˢ (closedBall 0 (n:ℝ) ∩ Dᶜ)
  have hC (n : ℕ) : IsCompact (f '' C n) :=
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right hD.isClosed_compl)).image mf
  have he : {a : Space d × ℝ≥0 | (a.2:ℝ) ∈ feasibleQueryRadii D a.1} =
      (Prod.fst ⁻¹' Dᶜ) ∪ ⋃ n, f '' C n := by
    ext ⟨c,r⟩
    constructor
    · intro h
      by_cases hc : c ∈ D
      · obtain ⟨w,hw,hr⟩ := h.2 hc
        let n := max ⌈dist c 0⌉₊ ⌈dist w 0⌉₊
        have h₁ : dist c 0 ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left ..))
        have h₂ : dist w 0 ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
        exact Or.inr (mem_iUnion.mpr ⟨n,(c,w),⟨h₁,h₂,hw⟩,Prod.ext rfl (NNReal.eq hr)⟩)
      · exact Or.inl hc
    · rintro (hc | hu)
      · exact ⟨r.2,fun h => False.elim (hc h)⟩
      · obtain ⟨n,⟨z,w⟩,hw,he⟩ := mem_iUnion.mp hu
        change (z,nndist z w) = (c,r) at he
        cases he
        exact ⟨dist_nonneg,fun _ => ⟨w,hw.2.2,rfl⟩⟩
  rw [he]
  exact (hD.measurableSet.compl.preimage measurable_fst).union (MeasurableSet.iUnion fun n => (hC n).isClosed.measurableSet)

/-- The action must also respect the previous record. After a miss
the next center lies outside; after a discovery it equals that point. -/
theorem measurableSet_protected_next_action {d : ℕ} {D : Set (Space d)} (hD : IsOpen D) :
    MeasurableSet {p : ProtectedQuery d × (Space d × ℝ≥0) |
      p.1.NextCenter D p.2.1 ∧ (p.2.2:ℝ) ∈ feasibleQueryRadii D p.2.1} := by
  let loc : QueryOutcome d → Space d := Sum.elim id (fun _ => 0)
  have ml : Measurable loc := measurable_id.sumElim measurable_const
  let hit (p : ProtectedQuery d × (Space d × ℝ≥0)) := p.1.outcome ∈ range Sum.inl
  have mh : MeasurableSet {p | hit p} :=
    measurableSet_range_inl.preimage (ProtectedQuery.measurable_outcome.comp measurable_fst)
  have hay : MeasurableSet {p : ProtectedQuery d × (Space d × ℝ≥0) | p.2.1 = loc p.1.outcome} :=
    measurableSet_eq_fun measurable_snd.fst (ml.comp (ProtectedQuery.measurable_outcome.comp measurable_fst))
  have he : {p : ProtectedQuery d × (Space d × ℝ≥0) | p.1.NextCenter D p.2.1} =
      ({p | hit p} ∩ {p | p.2.1 = loc p.1.outcome}) ∪ ({p | hit p}ᶜ ∩ {p | p.2.1 ∉ D}) := by
    ext ⟨⟨c,r,w⟩,a⟩
    cases w <;> simp [ProtectedQuery.NextCenter,ProtectedQuery.outcome,hit,loc]
  have hnext : MeasurableSet {p : ProtectedQuery d × (Space d × ℝ≥0) | p.1.NextCenter D p.2.1} := by
    rw [he]
    exact (mh.inter hay).union (mh.compl.inter (hD.measurableSet.compl.preimage measurable_snd.fst))
  exact hnext.inter ((measurableSet_protected_action hD).preimage measurable_snd)

end Capacity.Paper62
