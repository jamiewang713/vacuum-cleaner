import Capacity.CouplingExtension
import Capacity.BrownianCleanerCoupling

/-! Transfer a Brownian coupling through a second path coupling.
The common probability space is constructed by disintegration. In
particular, this does not assume that separately obtained concatenation
and Gaussian couplings happen to live on the same probability space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical ENNReal NNReal

namespace Capacity

universe u

def pathCouplingBad {d : ℕ} (H : ℕ) (e : ℕ → ℝ) : Set (Path d × Path d) :=
  {q | ∃ t ≤ H, e t < dist (q.1 t) (q.2 t)}

theorem measurableSet_pathCouplingBad {d : ℕ} (H : ℕ) (e : ℕ → ℝ) :
    MeasurableSet (pathCouplingBad (d := d) H e) := by
  unfold pathCouplingBad
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun t => (by simp : MeasurableSet {q : Path d × Path d | t ≤ H}).inter
    (measurableSet_lt measurable_const (by fun_prop))

theorem BrownianCleanerCoupling.measurableSet_bad {d : ℕ}
    {law : Parameters.FreshLaw d} {start : Space d}
    (q : BrownianCleanerCoupling.{u} law start) (hq : Measurable q.W)
    (H : ℕ) (e : ℕ → ℝ) : MeasurableSet (q.bad H e) := by
  unfold BrownianCleanerCoupling.bad
  simp only [Set.ofPred_exists, Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro t
  exact (by simp : MeasurableSet {ω : q.Ω | t ≤ H}).inter
    (measurableSet_lt measurable_const
      (((measurable_pi_apply t).comp hq).dist
        (measurable_const.add ((q.brownian_measurable t).const_smul q.σ))))

/-- The transferred coupling has the same Brownian motion and the same
diffusivity. The exceptional probabilities add unconditionally. -/
theorem BrownianCleanerCoupling.transfer {d : ℕ}
    {reference law : Parameters.FreshLaw d} {start : Space d}
    (q : BrownianCleanerCoupling.{u} reference start) (hq : Measurable q.W)
    (γ : Measure (Path d × Path d)) [IsProbabilityMeasure γ]
    (hactual : γ.map Prod.fst = law start) (hreference : γ.map Prod.snd = reference start)
    (H : ℕ) (e f : ℕ → ℝ) :
    ∃ w : BrownianCleanerCoupling.{u} law start,
      w.σ = q.σ ∧ Measurable w.W ∧
      w.μ (w.bad H (fun t => e t + f t)) ≤
        γ (pathCouplingBad H e) + q.μ (q.bad H f) := by
  let := q.probability
  let P := couplingExtension γ q.μ q.W hq
  have hfst : HasLaw Prod.fst q.μ P := couplingExtension_fst γ q.μ q.W hq
  have hjoint : HasLaw (fun a : q.Ω × Path d => (a.2, q.W a.1)) γ P :=
    couplingExtension_joint γ q.μ q.W hq (q.actual_law.map_eq.trans hreference.symm)
  have hW : HasLaw (fun a : q.Ω × Path d => a.2) (law start) P := by
    have hh : HasLaw Prod.fst (law start) γ := ⟨measurable_fst.aemeasurable, hactual⟩
    exact hh.fun_comp hjoint
  have hG : IsGaussianProcess (fun t (a : q.Ω × Path d) => q.B t a.1) P := by
    constructor
    intro I
    constructor
    have hm : Measurable (fun ω : q.Ω => I.restrict (fun t => q.B t ω)) :=
      measurable_pi_lambda _ (fun t => q.brownian_measurable t)
    have hmap : P.map (fun a : q.Ω × Path d => I.restrict (fun t => q.B t a.1)) =
        q.μ.map (fun ω : q.Ω => I.restrict (fun t => q.B t ω)) := by
      rw [← hfst.map_eq, Measure.map_map hm measurable_fst]
      rfl
    rw [hmap]
    exact (q.gaussian.hasGaussianLaw I).isGaussian_map
  let w : BrownianCleanerCoupling.{u} law start :=
    { Ω := q.Ω × Path d
      μ := P
      probability := inferInstance
      W := Prod.snd
      actual_law := hW
      B := fun t a => q.B t a.1
      brownian_measurable := fun t => (q.brownian_measurable t).comp measurable_fst
      gaussian := hG
      mean := fun t => by
        exact (hfst.integral_comp (q.brownian_measurable t).aestronglyMeasurable).trans (q.mean t)
      covariance := fun i j s t => by
        exact (hfst.covariance_fun_comp
          ((EuclideanSpace.proj i).continuous.measurable.comp (q.brownian_measurable s)).aemeasurable
          ((EuclideanSpace.proj j).continuous.measurable.comp (q.brownian_measurable t)).aemeasurable).trans
          (q.covariance i j s t)
      continuous_paths := (hfst.measurePreserving measurable_fst).quasiMeasurePreserving.ae
        q.continuous_paths
      σ := q.σ
      sigma_pos := q.sigma_pos }
  refine ⟨w, rfl, measurable_snd, ?_⟩
  have hsub : w.bad H (fun t => e t + f t) ⊆
      (fun a : q.Ω × Path d => (a.2, q.W a.1)) ⁻¹' pathCouplingBad H e ∪
        Prod.fst ⁻¹' q.bad H f := by
    rintro a ⟨t, ht, hbad⟩
    by_cases he : e t < dist (a.2 t) (q.W a.1 t)
    · exact Or.inl ⟨t, ht, he⟩
    · apply Or.inr
      refine ⟨t, ht, ?_⟩
      have htri := dist_triangle (a.2 t) (q.W a.1 t) (start + q.σ • q.B t a.1)
      change e t + f t < dist (a.2 t) (start + q.σ • q.B t a.1) at hbad
      linarith [le_of_not_gt he]
  have h₁ := hjoint.measure_eq (measurableSet_pathCouplingBad H e)
  have h₂ := hfst.measure_eq (q.measurableSet_bad hq H f)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h₁.le h₂.le))

end Capacity
