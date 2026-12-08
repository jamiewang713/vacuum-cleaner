import Capacity.BrownianCleanerCoupling

/-! Standard vector Brownian motion and transport to an enlarged space. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Capacity

structure StandardBrownianMotion {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → Space d) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (B t)
  gaussian : IsGaussianProcess B P
  mean : ∀ t, (∫ ω, B t ω ∂P) = 0
  covariance : ∀ i j s t, cov[fun ω => B s ω i, fun ω => B t ω j; P] =
    if i = j then (min s t : ℝ≥0) else 0
  continuous_paths : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)

theorem StandardBrownianMotion.pullback {d : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {Q : Measure Ξ}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P)
    {f : Ξ → Ω} (hf : Measurable f) (hlaw : HasLaw f P Q) :
    StandardBrownianMotion (fun t ω => B t (f ω)) Q where
  measurable t := (hB.measurable t).comp hf
  gaussian := by
    constructor
    intro I
    constructor
    have hm : Measurable (fun ω : Ω => I.restrict (fun t => B t ω)) :=
      measurable_pi_lambda _ (fun t => hB.measurable t)
    have hmap : Q.map (fun a : Ξ => I.restrict (fun t => B t (f a))) =
        P.map (fun ω : Ω => I.restrict (fun t => B t ω)) := by
      rw [← hlaw.map_eq, Measure.map_map hm hf]
      rfl
    rw [hmap]
    exact (hB.gaussian.hasGaussianLaw I).isGaussian_map
  mean t := (hlaw.integral_comp (hB.measurable t).aestronglyMeasurable).trans (hB.mean t)
  covariance i j s t := (hlaw.covariance_fun_comp
    ((EuclideanSpace.proj i).continuous.measurable.comp (hB.measurable s)).aemeasurable
    ((EuclideanSpace.proj j).continuous.measurable.comp (hB.measurable t)).aemeasurable).trans
      (hB.covariance i j s t)
  continuous_paths := (hlaw.measurePreserving hf).quasiMeasurePreserving.ae hB.continuous_paths

def StandardBrownianMotion.toCleanerCoupling {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P)
    {law : Parameters.FreshLaw d} {start : Space d} {W : Ω → Path d}
    (hW : HasLaw W (law start) P) {σ : ℝ} (hσ : 0 < σ) :
    BrownianCleanerCoupling law start where
  Ω := Ω
  μ := P
  probability := inferInstance
  W := W
  actual_law := hW
  B := B
  brownian_measurable := hB.measurable
  gaussian := hB.gaussian
  mean := hB.mean
  covariance := hB.covariance
  continuous_paths := hB.continuous_paths
  σ := σ
  sigma_pos := hσ

end Capacity
