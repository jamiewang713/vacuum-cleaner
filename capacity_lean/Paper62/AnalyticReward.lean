import Paper62.AnalyticTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integration of bounded continuation values with analytic strict
upper levels. The transition need only be jointly measurable in its
parameter and its independent noise. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity.Paper62

theorem aemeasurable_of_analytic_superlevels {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {v : Y → ℝ}
    (hv : ∀ t : ℝ, AnalyticSet {y | t < v y}) : AEMeasurable v μ := by
  have h : NullMeasurable v μ := measurable_of_Ioi fun t => nullMeasurableSet_analytic μ (hv t)
  exact h.aemeasurable

private theorem analytic_between {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {v : Y → ℝ}
    (hv : ∀ t : ℝ, AnalyticSet {y | t < v y}) : AnalyticSet {p : Y × ℝ | 0 < p.2 ∧ p.2 < v p.1} := by
  let A (q : ℚ) := Prod.fst ⁻¹' {y | (q:ℝ) < v y} ∩ (Prod.snd ⁻¹' Ioo 0 (q:ℝ))
  have he : {p : Y × ℝ | 0 < p.2 ∧ p.2 < v p.1} = ⋃ q, A q := by
    ext p
    constructor
    · rintro ⟨hp,hp'⟩
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hp'
      exact mem_iUnion.mpr ⟨q,hq',hp,hq⟩
    · intro hp
      obtain ⟨q,hq,hr,hs⟩ := mem_iUnion.mp hp
      exact ⟨hr,hs.trans hq⟩
  rw [he]
  refine AnalyticSet.iUnion fun q => ?_
  exact analytic_inter ((hv q).preimage continuous_fst)
    (isOpen_Ioo.preimage continuous_snd).measurableSet.analyticSet

private theorem subgraph_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (mf : AEMeasurable f μ) (hf : ∀ x, f x ∈ Icc 0 1) :
    (μ.prod (volume.restrict (Ioo 0 1 : Set ℝ))) {p : Ω × ℝ | 0 < p.2 ∧ p.2 < f p.1} =
      ENNReal.ofReal (∫ ω, f ω ∂μ) := by
  let A := regionBetween (fun _ : Ω => (0:ℝ)) f univ
  have he : {p : Ω × ℝ | 0 < p.2 ∧ p.2 < f p.1} = A := by ext p; simp [A,regionBetween]
  have hsub : A ⊆ univ ×ˢ Ioo 0 (1:ℝ) := fun p hp => ⟨trivial,hp.2.1,hp.2.2.trans_le (hf _).2⟩
  have hm : μ.prod (volume.restrict (Ioo 0 1 : Set ℝ)) = (μ.prod volume).restrict (univ ×ˢ Ioo 0 1) := by
    simpa using (Measure.prod_restrict (μ := μ) (ν := (volume : Measure ℝ)) univ (Ioo 0 1))
  have fi : Integrable f μ := (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hf x).1] using (hf x).2)
  rw [he,hm,Measure.restrict_eq_self _ hsub,ofReal_integral_eq_lintegral_ofReal fi
    (Filter.Eventually.of_forall fun x => (hf x).1)]
  simpa [A] using (volume_regionBetween_eq_lintegral (μ := μ) (f := fun _ : Ω => (0:ℝ))
    (g := f) (s := univ) aemeasurable_const (by simpa using mf) MeasurableSet.univ)

/-- Upper semianalytic continuation payoffs in [0,1] retain analytic
strict upper levels after a Borel transition and integration. -/
theorem analytic_transition_reward {X Y Ω : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {T : X × Ω → Y} (mT : Measurable T)
    {v : Y → ℝ} (mv : ∀ t : ℝ, AnalyticSet {y | t < v y}) (hv : ∀ y, v y ∈ Icc 0 1) (t : ℝ) :
    AnalyticSet {x | t < ∫ ω, v (T (x,ω)) ∂μ} := by
  by_cases ht : t < 0
  · have he : {x | t < ∫ ω, v (T (x,ω)) ∂μ} = univ :=
      eq_univ_of_forall fun x => ht.trans_le (integral_nonneg fun ω => (hv (T (x,ω))).1)
    rw [he]
    exact MeasurableSet.univ.analyticSet
  let uniform := (volume : Measure ℝ).restrict (Ioo 0 1)
  let _ : IsFiniteMeasure uniform := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let S (p : X × (Ω × ℝ)) := (T (p.1,p.2.1),p.2.2)
  have mS : Measurable S := (mT.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have h := analytic_transition_measure (μ.prod uniform) mS (analytic_between mv) (ENNReal.ofReal t)
  have he (x : X) : μ.prod uniform {p : Ω × ℝ | S (x,p) ∈ {z : Y × ℝ | 0 < z.2 ∧ z.2 < v z.1}} =
      ENNReal.ofReal (∫ ω, v (T (x,ω)) ∂μ) := by
    have mx : Measurable (fun ω => T (x,ω)) := mT.comp (measurable_const.prodMk measurable_id)
    apply subgraph_mass μ _ (fun ω => hv (T (x,ω)))
    exact (aemeasurable_of_analytic_superlevels (μ.map _) mv).comp_aemeasurable mx.aemeasurable
  simpa only [he,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_gt ht)] using h

end Capacity.Paper62
