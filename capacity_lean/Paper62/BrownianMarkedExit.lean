import Paper62.BrownianStrongRestart
import Paper62.BrownianExitPosition

/-! The radius, holding time, and spatial displacement at a Brownian exit
with a fresh random radius. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity.Paper62

abbrev SphereExitRecord (d : ℕ) := ℝ × ℝ≥0 × Space d

def sphereExitTime {d : ℕ} (r : ℝ) (f : BrownianTrajectory d) : ℝ≥0 :=
  (brownianBallExit (fun t (p : BrownianTrajectory d) => p t) r f).toNNReal

/-- Radius, elapsed time, and displacement in the covariance tI/d normalization. -/
def sphereExitRecord {d : ℕ} (r : ℝ) (f : BrownianTrajectory d) : SphereExitRecord d :=
  (r,sphereExitTime r f,brownianExitPosition (fun t (p : BrownianTrajectory d) => p t) r f)

def sphereExitStep {d : ℕ} (r : ℝ) (f : BrownianTrajectory d) :=
  (sphereExitRecord r f,trajectoryAfter (sphereExitTime r f) f)

theorem measurable_sphereExitStep {d : ℕ} :
    Measurable (Function.uncurry (sphereExitStep (d := d))) := by
  have htime : Measurable (Function.uncurry (sphereExitTime (d := d))) :=
    (measurable_random_exit (B := fun t (f : BrownianTrajectory d) => f t)
      measurable_trajectory_eval (fun f => f.continuous) measurable_id).ennreal_toNNReal
  have hpos := measurable_random_exitPosition (B := fun t (f : BrownianTrajectory d) => f t)
    measurable_trajectory_eval (fun f => f.continuous) (measurable_id (α := ℝ))
  exact (measurable_fst.prodMk (htime.prodMk hpos)).prodMk
    (continuous_trajectoryAfter.measurable.comp (htime.prodMk measurable_snd))

theorem fixed_radius_exit_restart {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) (hd : 0 < d)
    {r : ℝ} (hr : 0 ≤ r) :
    Q.map (sphereExitStep r) = (Q.map (sphereExitRecord r)).prod Q := by
  let T := sphereExitTime (d := d) r
  let obs (f : BrownianTrajectory d) := (T f,trajectoryBefore (T f) f)
  let read (v : ℝ≥0 × BrownianTrajectory d) : SphereExitRecord d :=
    (r,v.1,(Real.sqrt d)⁻¹ • v.2 v.1)
  have mr : Measurable read := measurable_const.prodMk (measurable_fst.prodMk
    ((continuous_eval.comp (continuous_snd.prodMk continuous_fst)).measurable.const_smul (Real.sqrt d)⁻¹))
  have mT : Measurable T := (brownianBallExit_measurable hQ.measurable (fun f => f.continuous) r).ennreal_toNNReal
  have mo : Measurable obs := mT.prodMk (continuous_trajectoryBefore.measurable.comp (mT.prodMk measurable_id))
  let F (f : BrownianTrajectory d) := (obs f,trajectoryAfter (T f) f)
  have mf : Measurable F := mo.prodMk (continuous_trajectoryAfter.measurable.comp (mT.prodMk measurable_id))
  have hrst : Q.map F = (Q.map obs).prod Q := brownian_ball_exit_restart hQ hd hr
  have hread (f : BrownianTrajectory d) : read (obs f) = sphereExitRecord r f := by
    change (r,T f,(Real.sqrt d)⁻¹ • f (min (T f) (T f))) = (r,T f,(Real.sqrt d)⁻¹ • f (T f))
    rw [min_self]
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  have hp := (show MeasurePreserving read (Q.map obs) ((Q.map obs).map read) from ⟨mr,rfl⟩).prod
    (MeasurePreserving.id Q)
  have hl := congrArg (Measure.map (Prod.map read (id (α := BrownianTrajectory d)))) hrst
  rw [Measure.map_map hp.measurable mf,hp.map_eq,Measure.map_map mr mo] at hl
  change Q.map (fun x => (sphereExitRecord r x,trajectoryAfter (T x) x)) = _
  simpa only [Function.comp_def,Prod.map,F,id_eq,hread] using hl

/-- Sampling the radius independently leaves the full Brownian future
independent of the radius, exit clock, and exit displacement together. -/
theorem independent_radius_exit_restart {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) (hd : 0 < d)
    {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    (R : A → ℝ) (mR : Measurable R) (hR : ∀ a, 0 ≤ R a) :
    (ν.prod Q).map (fun z => sphereExitStep (R z.1) z.2) =
      ((ν.prod Q).map (fun z => sphereExitRecord (R z.1) z.2)).prod Q := by
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  let G (z : A × BrownianTrajectory d) := sphereExitStep (R z.1) z.2
  have mG : Measurable G := measurable_sphereExitStep.comp ((mR.comp measurable_fst).prodMk measurable_snd)
  symm
  apply Measure.prod_eq
  intro s u hs hu
  change (ν.prod Q).map G (s ×ˢ u) = ((ν.prod Q).map (fun z => (G z).1)) s * Q u
  rw [Measure.map_apply mG (hs.prod hu),Measure.prod_apply (mG (hs.prod hu)),
    Measure.map_apply mG.fst hs,Measure.prod_apply (mG.fst hs),← lintegral_mul_const' _ _ (measure_ne_top Q u)]
  apply lintegral_congr
  intro a
  have hm : Measurable (sphereExitStep (d := d) (R a)) :=
    measurable_sphereExitStep.comp (measurable_const.prodMk measurable_id)
  have hh := congrArg (fun μ : Measure (SphereExitRecord d × BrownianTrajectory d) => μ (s ×ˢ u))
    (fixed_radius_exit_restart hQ hd (hR a))
  have mr : Measurable (sphereExitRecord (d := d) (R a)) := hm.fst
  rwa [Measure.map_apply hm (hs.prod hu),Measure.prod_prod,Measure.map_apply mr hs] at hh

end Capacity.Paper62
