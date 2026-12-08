import Paper62.FreshSuffixTest

/-! Disintegrate a trajectory coupling over the actual greedy path of
the given Poisson cloud, retaining the cloud itself as the first marginal. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Capacity.Paper62

theorem realize_coupling_on_poisson_cloud {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Ξ → Path d} (mX : Measurable X)
    (walk : HasLaw X (poissonGreedyLaw μ cfg 0) P)
    {F : Ξ → BrownianTrajectory d} (bm : StandardBrownianMotion (fun t w => F w t) P) :
    ∃ Q : Measure (Ω × BrownianTrajectory d), IsProbabilityMeasure Q ∧ HasLaw Prod.fst μ Q ∧
      StandardBrownianMotion (fun t z => z.2 t) Q ∧
      HasLaw (fun z : Ω × BrownianTrajectory d => (z.2,greedyPath (cfg z.1).1 0))
        (P.map (fun w => (F w,X w))) Q := by
  let := hp.isProbabilityMeasure
  let Y (ω : Ω) := greedyPath (cfg ω).1 0
  have law := hp.greedyPath_hasLaw (0:Space d)
  let y := law.aemeasurable.mk Y
  have my : Measurable y := law.aemeasurable.measurable_mk
  let γ := P.map (fun w => (F w,X w))
  have mF : Measurable F := measurable_trajectory bm.measurable
  have pair := mF.prodMk mX
  let : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_map pair.aemeasurable
  have same : μ.map y = γ.map Prod.snd := by
    rw [show γ=P.map (fun w => (F w,X w)) from rfl,Measure.map_map measurable_snd pair]
    exact (Measure.map_congr law.aemeasurable.ae_eq_mk.symm).trans (law.map_eq.trans walk.map_eq.symm)
  let Q := couplingExtension γ μ y my
  have fstLaw := couplingExtension_fst γ μ y my
  have joint := couplingExtension_joint γ μ y my same
  have replaceY := (fstLaw.measurePreserving measurable_fst).quasiMeasurePreserving.ae law.aemeasurable.ae_eq_mk
  have full : HasLaw (fun z : Ω × BrownianTrajectory d => (z.2,Y z.1)) γ Q := by
    apply joint.congr
    filter_upwards [replaceY] with z hz
    exact congrArg (fun v => (z.2,v)) hz
  have marginal : HasLaw (Prod.snd : Ω × BrownianTrajectory d → _) (P.map F) Q := by
    have first : HasLaw (Prod.fst : BrownianTrajectory d × Path d → _) (P.map F) γ :=
      ⟨measurable_fst.aemeasurable,Measure.map_map measurable_fst pair⟩
    exact first.comp full
  exact ⟨Q,inferInstance,fstLaw,(standardBrownian_trajectory_law bm (fun w => (F w).continuous)).pullback measurable_snd marginal,full⟩

end Capacity.Paper62
