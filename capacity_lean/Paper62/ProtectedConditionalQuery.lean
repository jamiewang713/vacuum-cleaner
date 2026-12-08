import Paper62.ProtectedPlayLaw
import Paper62.ProtectedSearchLaw

/-! Explicit hit and survival probabilities against a test of the
controller's seed and its actual finite query history. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

universe u v
variable {d : ℕ} {D : Set (Space d)} {E : Type u} {Ω : Type v} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem next_query_event_integral (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ)
    {A : Set ((E × QueryHistory d n) × QueryOutcome d)} (hA : MeasurableSet A) :
    let M := ν.prod μ
    let S (p : E × Ω) := (p.1,π.history p.1 (cfg p.2) n)
    let O (s : E × QueryHistory d n) := protectedSearch (unseenRegion D s.2) (π.action n s).1 (π.action n s).2
    M {p | (S p,O (S p) (cfg p.2)) ∈ A} =
      ∫⁻ s, μ {w | (s,O s (cfg w)) ∈ A} ∂M.map S := by
  intro M S O
  let := hp.isProbabilityMeasure
  let Z := E × QueryHistory d n
  have ms : Measurable S := measurable_fst.prodMk
    ((π.measurable_history hD n).comp (measurable_fst.prodMk (hc.comp measurable_snd)))
  have mo {Ξ : Type (max u v)} [MeasurableSpace Ξ] {s : Ξ → Z} {q : Ξ → Configuration d} (m : Measurable s) (mq : Measurable q) :
      Measurable (fun w => O (s w) (q w)) :=
    measurable_protectedSearch (U := fun w => unseenRegion D (s w).2) mq
      ((measurableSet_unseenRegion hD).preimage ((m.snd.comp measurable_fst).prodMk measurable_snd))
      (((π.measurable_action n).comp m).fst) (((π.measurable_action n).comp m).snd)
  have mr : Measurable (fun p : Z × Ω => (p.1,O p.1 (cfg p.2))) :=
    measurable_fst.prodMk (mo measurable_fst (hc.comp measurable_snd))
  have ml : Measurable (fun p : E × Ω => (S p,O (S p) (cfg p.2))) :=
    ms.prodMk (mo ms (hc.comp measurable_snd))
  have h := π.next_query_joint_law hp hc hD hb ν n
  change M.map (fun p => (S p,O (S p) (cfg p.2))) = ((M.map S).prod μ).map (fun p => (p.1,O p.1 (cfg p.2))) at h
  have hv := congrArg (fun m : Measure (Z × QueryOutcome d) => m A) h
  rw [Measure.map_apply ml hA,Measure.map_apply mr hA,Measure.prod_apply (hA.preimage mr)] at hv
  exact hv

/-- Conditional discovery density at the next adaptive query. The landing
test may depend jointly on the external seed, all prior records and w. -/
theorem next_query_hit_density (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) {B : Set ((E × QueryHistory d n) × Space d)}
    (hB : MeasurableSet B) :
    let M := ν.prod μ
    let S (p : E × Ω) := (p.1,π.history p.1 (cfg p.2) n)
    let O (s : E × QueryHistory d n) := protectedSearch (unseenRegion D s.2) (π.action n s).1 (π.action n s).2
    M {p | ∃ w, (S p,w) ∈ B ∧ O (S p) (cfg p.2) = Sum.inl w} =
      ∫⁻ s, ∫⁻ w in (((fun w => (s,w)) ⁻¹' B) ∩ closedBall (π.action n s).1 (π.action n s).2) ∩ unseenRegion D s.2,
        ENNReal.ofReal (Real.exp (-volume.real (ball (π.action n s).1 (dist (π.action n s).1 w) ∩ unseenRegion D s.2)))
        ∂volume ∂M.map S := by
  intro M S O
  let Z := E × QueryHistory d n
  let A := {p : Z × QueryOutcome d | ∃ w, (p.1,w) ∈ B ∧ p.2 = Sum.inl w}
  have hA : MeasurableSet A := by
    let val : QueryOutcome d → Space d := Sum.elim id (fun _ => 0)
    have mv : Measurable val := measurable_id.sumElim measurable_const
    have heq : A = (Prod.snd ⁻¹' range Sum.inl) ∩ (fun p : Z × QueryOutcome d => (p.1,val p.2)) ⁻¹' B := by
      ext ⟨s,o⟩
      cases o <;> simp [A,val]
    rw [heq]
    exact (measurableSet_range_inl.preimage measurable_snd).inter (hB.preimage (measurable_fst.prodMk (mv.comp measurable_snd)))
  apply (next_query_event_integral hp hc π hD hb ν n hA).trans
  apply lintegral_congr
  intro s
  have hU : MeasurableSet (unseenRegion D s.2) := (measurableSet_unseenRegion hD).preimage
    ((measurable_const (a := s.2)).prodMk measurable_id)
  exact protectedSearch_hit_density hp hd hU (hB.preimage measurable_prodMk_left) _ _

/-- Conditional atom at the preselected cutoff, including queries
testing no new volume. -/
theorem next_query_no_hit (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) {B : Set (E × QueryHistory d n)} (hB : MeasurableSet B) :
    let M := ν.prod μ
    let S (p : E × Ω) := (p.1,π.history p.1 (cfg p.2) n)
    let O (s : E × QueryHistory d n) := protectedSearch (unseenRegion D s.2) (π.action n s).1 (π.action n s).2
    M {p | S p ∈ B ∧ O (S p) (cfg p.2) = Sum.inr ()} =
      ∫⁻ s in B, ENNReal.ofReal (Real.exp (-volume.real (unseenRegion D s.2 ∩
        closedBall (π.action n s).1 (π.action n s).2))) ∂M.map S := by
  intro M S O
  let A := B ×ˢ ({Sum.inr ()} : Set (QueryOutcome d))
  have he : ({Sum.inr ()} : Set (QueryOutcome d)) = range Sum.inr := by
    ext o
    cases o <;> simp
  have hA : MeasurableSet A := hB.prod (he ▸ measurableSet_range_inr)
  apply (next_query_event_integral hp hc π hD hb ν n hA).trans
  rw [← lintegral_indicator hB]
  apply lintegral_congr
  intro s
  have hU : MeasurableSet (unseenRegion D s.2) := (measurableSet_unseenRegion hD).preimage
    ((measurable_const (a := s.2)).prodMk measurable_id)
  by_cases hs : s ∈ B
  · simp only [A,mem_prod,hs,true_and,mem_singleton_iff,indicator_of_mem]
    exact protectedSearch_no_hit hp hU _ _
  · simp [A,hs]

end Capacity.Paper62.ProtectedPolicy
