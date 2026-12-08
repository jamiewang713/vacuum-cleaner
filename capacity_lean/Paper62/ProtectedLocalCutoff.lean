import Paper62.ProtectedPlayLaw
import Capacity.DemonBoundary

/-! Projecting a real global query. The child's cutoff is specified by
the search outside the child. Agreement includes the stopped radius and
the outcome when some other region wins. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal Classical

namespace Capacity.Paper62

def competingCutoff {d : ℕ} (U V : Set (Space d)) (c : Space d) (L : ℝ≥0) (q : Configuration d) :=
  (queryRecord c L (protectedSearch (U \ V) c L q)).radius

private theorem search_radius_le {d : ℕ} (U : Set (Space d)) (c : Space d) (L : ℝ≥0)
    (q : Configuration d) : (queryRecord c L (protectedSearch U c L q)).radius ≤ L := by
  cases he : protectedSearch U c L q with
  | inr u => exact le_rfl
  | inl w =>
    change dist c w ≤ (L:ℝ)
    simpa only [mem_closedBall,dist_comm w c] using (protectedSearch_hit_spec he).1.1.2.2

/-- This is a pathwise identity whenever different unseen atoms have
different distances to the current center. -/
theorem project_search_at_competing_cutoff {d : ℕ} (U V : Set (Space d)) (c : Space d)
    (L : ℝ≥0) (q : Configuration d) (ht : Set.InjOn (dist c) (q.1 ∩ U)) :
    let l := competingCutoff U V c L q
    (queryRecord c L (protectedSearch U c L q)).project V =
      queryRecord c l (protectedSearch (U ∩ V) c l q) := by
  intro l
  have hl : l ≤ L := search_radius_le _ _ _ _
  cases he : protectedSearch U c L q with
  | inr u =>
    cases u
    have hh := (protectedSearch_none_iff _ _ _ _).mp he
    have miss (A : Set (Space d)) (hA : A ⊆ U) : protectedSearch A c L q = Sum.inr () :=
      (protectedSearch_none_iff _ _ _ _).mpr (hh.mono_right (inter_subset_inter_left _ hA))
    have heq : l = L := by dsimp [l,competingCutoff]; rw [miss _ sdiff_subset]; rfl
    rw [heq,miss _ inter_subset_left]
    rfl
  | inl w =>
    have hw := protectedSearch_hit_spec he
    have shrink {A : Set (Space d)} {r : ℝ≥0} (hAU : A ⊆ U) (hr : r ≤ L) (hm : w ∈ A)
        (hwr : dist c w ≤ r) : protectedSearch A c r q = Sum.inl w := by
      apply protectedSearch_eq_of_choice
      refine ⟨⟨⟨hw.1.1.1,hm,mem_closedBall.mpr ((dist_comm w c).le.trans hwr)⟩,by simp⟩,?_⟩
      intro y hy
      exact hw.2 y ⟨⟨hy.1.1,hAU hy.1.2.1,closedBall_subset_closedBall (show (r:ℝ) ≤ L from hr) hy.1.2.2⟩,hy.2⟩
    have hwL : dist c w ≤ L := by simpa only [mem_closedBall,dist_comm w c] using hw.1.1.2.2
    by_cases hv : w ∈ V
    · have hwl : dist c w ≤ l := by
        dsimp [l,competingCutoff]
        cases hcomp : protectedSearch (U \ V) c L q with
        | inr u => exact hwL
        | inl z =>
          have hz := protectedSearch_hit_spec hcomp
          exact (hw.2 z ⟨⟨hz.1.1.1,hz.1.1.2.1.1,hz.1.1.2.2⟩,hz.1.2⟩).1
      rw [shrink inter_subset_left hl ⟨hw.1.1.2.1,hv⟩ hwl]
      simp [ProtectedQuery.project,queryRecord,hv]
    · have out := shrink (A := U \ V) sdiff_subset le_rfl ⟨hw.1.1.2.1,hv⟩ hwL
      have heq : l = nndist c w := by dsimp [l,competingCutoff]; rw [out]; rfl
      have hmiss : protectedSearch (U ∩ V) c l q = .inr () := by
        apply (protectedSearch_none_iff _ _ _ _).mpr
        apply Set.disjoint_left.mpr
        intro y hy hyA
        have hyr : dist c y ≤ dist c w := by simpa only [mem_closedBall,heq,coe_nndist,dist_comm y c] using hyA.2
        have hwy := (hw.2 y ⟨⟨hy,hyA.1.1,closedBall_subset_closedBall (show (l:ℝ) ≤ L from hl) hyA.2⟩,by simp⟩).1
        have hyw := ht ⟨hy,hyA.1.1⟩ ⟨hw.1.1.1,hw.1.1.2.1⟩ (le_antisymm hyr hwy)
        exact hv (hyw ▸ hyA.1.2)
      rw [hmiss,heq]
      simp [ProtectedQuery.project,queryRecord,hv]

/-- At a fixed past the preselected competing cutoff and the entire
unseen child cloud are independent under the fresh Poisson law. -/
theorem competingCutoff_indep {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    {U V : Set (Space d)} (hU : MeasurableSet U) (hV : MeasurableSet V) (c : Space d) (L : ℝ≥0) :
    IndepFun (fun w => (competingCutoff U V c L (cfg w) : ℝ))
      (fun w => restrictConfiguration (U ∩ V) (cfg w)) μ := by
  let C := U \ V
  have hC : MeasurableSet C := hU.diff hV
  have hi := hp.restricted_configurations_independent hC (hU.inter hV)
    (Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2)
  have mO : Measurable (protectedSearch C c L) := measurable_protectedSearch (U := fun _ => C)
    measurable_id (hC.preimage measurable_snd) measurable_const measurable_const
  have hh := hi.comp ((measurable_queryRadius c L).comp mO) measurable_id
  simpa only [Function.comp_def,search_restrict_unseen,id_eq,C,competingCutoff] using hh

namespace ProtectedPolicy

/-- No radial ties in any bounded protected region at the next
adaptively selected center, with one fixed original Poisson cloud. -/
theorem history_radial_injective {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) {D : Set (Space d)} (π : ProtectedPolicy d D E) (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    ∀ᵐ p : E × Ω ∂ν.prod μ, let h := π.history p.1 (cfg p.2) n
      Set.InjOn (dist (π.action n (p.1,h)).1) ((cfg p.2).1 ∩ unseenRegion D h) := by
  let := hp.isProbabilityMeasure
  let M := ν.prod μ
  let Z := E × QueryHistory d n
  let S (p : E × Ω) : Z := (p.1,π.history p.1 (cfg p.2) n)
  let R (s : Z) (q : Configuration d) := restrictConfiguration (unseenRegion D s.2) q
  let X (p : E × Ω) := (S p,R (S p) (cfg p.2))
  let Y (p : Z × Ω) := (p.1,R p.1 (cfg p.2))
  have mS : Measurable S := measurable_fst.prodMk
    ((π.measurable_history hD n).comp (measurable_fst.prodMk (hc.comp measurable_snd)))
  have mX : Measurable X := mS.prodMk (measurable_moving_restrictConfiguration (hc.comp measurable_snd)
    ((measurableSet_unseenRegion hD).preimage ((mS.snd.comp measurable_fst).prodMk measurable_snd)))
  have mY : Measurable Y := measurable_fst.prodMk (measurable_moving_restrictConfiguration (hc.comp measurable_snd)
    ((measurableSet_unseenRegion hD).preimage ((measurable_snd.comp measurable_fst.fst).prodMk measurable_snd)))
  let P (s : Z × Configuration d) := Set.InjOn (dist (π.action n s.1).1) s.2.1
  have hP : MeasurableSet {s | P s} := measurableSet_radialInjective measurable_snd
    ((π.measurable_action n).fst.comp measurable_fst)
  have H : M.map X = ((M.map S).prod μ).map Y := π.history_exterior_joint_law hp hc hD hb ν n
  apply (ae_map_iff mX.aemeasurable hP).mp
  rw [H]
  apply (ae_map_iff mY.aemeasurable hP).mpr
  apply (Measure.ae_prod_iff_ae_ae (hP.preimage mY)).mpr (Filter.Eventually.of_forall fun s => ?_)
  filter_upwards [hp.radial_injective_ae hd (π.action n s).1] with w hw
  exact (hw _ (mem_insert ..)).mono inter_subset_left

/-- On one full-probability event the projected record of each query at
each completed time is realized inside every child by its competing cutoff. -/
theorem project_history_queries {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) {D : Set (Space d)} (π : ProtectedPolicy d D E) (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) (ν : Measure E) [IsProbabilityMeasure ν] :
    ∀ᵐ p : E × Ω ∂ν.prod μ, ∀ n : ℕ, ∀ V : Set (Space d),
      let h := π.history p.1 (cfg p.2) n
      let a := π.action n (p.1,h)
      let U := unseenRegion D h
      let l := competingCutoff U V a.1 a.2 (cfg p.2)
      ((π.history p.1 (cfg p.2) (n+1) (Fin.last n)).project V) =
        queryRecord a.1 l (protectedSearch (U ∩ V) a.1 l (cfg p.2)) := by
  filter_upwards [ae_all_iff.mpr (π.history_radial_injective hp hc hd hD hb ν)] with p h
  intro n V
  dsimp only
  rw [history,Fin.snoc_last]
  exact project_search_at_competing_cutoff _ _ _ _ _ (h n)

end ProtectedPolicy
end Capacity.Paper62
