import Capacity.DemonStep

/-! Mixing a one-query independent-copy identity over a random past. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Capacity.Paper62

theorem mix_query_refresh {Z A B Ω : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Ω] (σ : Measure Z) [SFinite σ]
    (μ : Measure Ω) [SFinite μ] (f : Z × Ω → A) (g : Z × Ω → B) (r : A × Ω → B)
    (mf : Measurable f) (mg : Measurable g) (mr : Measurable r)
    (hs : ∀ z : Z, μ.map (fun w => (f (z,w),g (z,w))) =
      (μ.prod μ).map (fun p : Ω × Ω => (f (z,p.1),r (f (z,p.1),p.2)))) :
    (σ.prod μ).map (fun p => (f p,g p)) = (((σ.prod μ).map f).prod μ).map (fun p => (p.1,r p)) := by
  ext1 E hE
  have mR : Measurable (fun p : A × Ω => (p.1,r p)) := measurable_fst.prodMk mr
  have mQ : Measurable (fun p : (Z × Ω) × Ω => (f p.1,r (f p.1,p.2))) :=
    (mf.comp measurable_fst).prodMk (mr.comp ((mf.comp measurable_fst).prodMk measurable_snd))
  have mm : Measurable (Prod.map f (id : Ω → Ω)) := mf.prodMap measurable_id
  have heq : (((σ.prod μ).map f).prod μ) = ((σ.prod μ).prod μ).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map (σ.prod μ) μ mf measurable_id
  rw [heq,Measure.map_map mR mm,Measure.map_apply (mf.prodMk mg) hE]
  change _ = ((σ.prod μ).prod μ).map (fun p => (f p.1,r (f p.1,p.2))) E
  rw [Measure.map_apply mQ hE,Measure.prod_apply (hE.preimage (mf.prodMk mg)),
    Measure.prod_apply (hE.preimage mQ),lintegral_prod]
  · apply lintegral_congr
    intro z
    have H := congrArg (fun m : Measure (A × B) => m E) (hs z)
    have ml : Measurable (fun w => (f (z,w),g (z,w))) := (mf.prodMk mg).comp measurable_prodMk_left
    have ma : Measurable (fun p : Ω × Ω => f (z,p.1)) := (mf.comp measurable_prodMk_left).comp measurable_fst
    have mZ : Measurable (fun p : Ω × Ω => (f (z,p.1),r (f (z,p.1),p.2))) :=
      ma.prodMk (mr.comp (ma.prodMk measurable_snd))
    rw [Measure.map_apply ml hE,Measure.map_apply mZ hE,Measure.prod_apply (hE.preimage mZ)] at H
    exact H
  · exact (measurable_measure_prodMk_left (hE.preimage mQ)).aemeasurable

end Capacity.Paper62
