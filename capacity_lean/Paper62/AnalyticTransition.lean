import Paper62.ContinuationValue
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.LiminfLimsup

/-! Analytic upper level sets of transition probabilities. The parameter
and the outcome are Polish, while the independent noise may be carried
by an arbitrary measurable space. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Capacity.Paper62

private theorem compact_baire_box (k : ℕ → ℕ) : IsCompact (Iic k) := by
  rw [← pi_univ_Iic]
  exact isCompact_univ_pi fun i => (finite_Iic (k i)).isCompact

private theorem closed_baire_box_image {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] [T2Space Y]
    {f : (ℕ → ℕ) → Y} (hf : Continuous f) :
    IsClosed {p : (ℕ → ℕ) × Y | p.2 ∈ f '' Iic p.1} := by
  apply isSeqClosed_iff_isClosed.mp
  intro s x hs hx
  choose b hb he using hs
  have hcoord (i : ℕ) : Tendsto (fun m => (s m).1 i) atTop (𝓝 (x.1 i)) :=
    ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hx
  choose j hj using fun i => (hcoord i).bddAbove_range
  have hbj (m : ℕ) : b m ∈ Iic j := fun i => (hb m i).trans (hj i (mem_range_self m))
  obtain ⟨v,_,φ,hφ,hv⟩ := (compact_baire_box j).tendsto_subseq hbj
  have hlim : f v = x.2 := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hv)
    (show Tendsto (f ∘ b ∘ φ) atTop (𝓝 x.2) from by
      simpa only [Function.comp_def,he] using continuous_snd.continuousAt.tendsto.comp (hx.comp hφ.tendsto_atTop))
  exact ⟨v,fun i => le_of_tendsto_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hv)
    ((hcoord i).comp hφ.tendsto_atTop) (fun m => hb (φ m) i),hlim⟩

/-- The mass of the continuous image of Baire space is approximated
from below by images of coordinatewise bounded compact sets. -/
theorem measure_range_baire_gt {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {f : (ℕ → ℕ) → Y} (hf : Continuous f) (t : ℝ≥0∞) :
    t < μ (range f) ↔ ∃ k : ℕ → ℕ, t < μ (f '' Iic k) := by
  constructor
  · intro h
    let A := toMeasurable μ (range f)
    let ν := μ.restrict A
    obtain ⟨g,mg,hg⟩ := measurable_lift_baire μ f hf
    have he : ∀ᵐ x ∂ν, f (g x) = x := by
      filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem (measurableSet_toMeasurable μ (range f))] with x hx hxt
      exact hx hxt
    let σ := ν.map g
    have huniv : σ univ = μ (range f) := by
      simp [σ,ν,A,Measure.map_apply mg]
    obtain ⟨K,_,hK,hKmass⟩ := MeasurableSet.univ.exists_lt_isCompact (huniv.symm ▸ h)
    choose k hk using fun i : ℕ => (hK.image (continuous_apply i)).bddAbove
    have hsub : K ⊆ Iic k := fun b hb i => hk i ⟨b,hb,rfl⟩
    refine ⟨k,hKmass.trans_le ?_⟩
    change ν.map g K ≤ _
    rw [Measure.map_apply mg hK.isClosed.measurableSet]
    apply le_trans (measure_mono_ae (μ := ν) ?_) (Measure.restrict_le_self (s := A) _)
    filter_upwards [he] with x hx hpre
    exact ⟨g x,hsub hpre,hx⟩
  · rintro ⟨k,hk⟩
    exact hk.trans_le (measure_mono (image_subset_range ..))

/-- For a jointly Borel transition driven by fixed independent noise,
the probability of an analytic set has analytic strict upper levels. -/
theorem analytic_transition_measure {X Y Ω : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {T : X × Ω → Y} (mT : Measurable T)
    {A : Set Y} (hA : AnalyticSet A) (t : ℝ≥0∞) :
    AnalyticSet {x | t < μ {ω | T (x,ω) ∈ A}} := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f,hf,rfl⟩
  · simpa using (MeasurableSet.empty : MeasurableSet (∅ : Set X)).analyticSet
  · let K (k : ℕ → ℕ) := f '' Iic k
    let B := {p : (X × (ℕ → ℕ)) × Ω | T (p.1.1,p.2) ∈ K p.1.2}
    have mB : MeasurableSet B := (closed_baire_box_image hf).measurableSet.preimage
      (measurable_fst.snd.prodMk (mT.comp (measurable_fst.fst.prodMk measurable_snd)))
    let P := {p : X × (ℕ → ℕ) | t < μ (Prod.mk p ⁻¹' B)}
    have mP : MeasurableSet P := measurableSet_lt measurable_const (measurable_measure_prodMk_left mB)
    have he : {x | t < μ {ω | T (x,ω) ∈ range f}} = Prod.fst '' P := by
      ext x
      let F (ω : Ω) := T (x,ω)
      have mF : Measurable F := mT.comp (measurable_const.prodMk measurable_id)
      have hRange : AnalyticSet (range f) := by rw [AnalyticSet]; exact Or.inr ⟨f,hf,rfl⟩
      have mA := nullMeasurableSet_analytic (μ.map F) hRange
      change t < μ (F ⁻¹' range f) ↔ _
      rw [← Measure.map_apply₀ mF.aemeasurable mA,measure_range_baire_gt _ hf]
      constructor
      · rintro ⟨k,hk⟩
        rw [Measure.map_apply mF ((compact_baire_box k).image hf).isClosed.measurableSet] at hk
        exact ⟨(x,k),hk,rfl⟩
      · rintro ⟨⟨x,k⟩,hk,rfl⟩
        exact ⟨k,by rwa [Measure.map_apply mF ((compact_baire_box k).image hf).isClosed.measurableSet]⟩
    rw [he]
    exact mP.analyticSet.image_of_continuous continuous_fst

end Capacity.Paper62
