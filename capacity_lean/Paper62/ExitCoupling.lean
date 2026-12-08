import Paper62.BrownianExitPosition
import Paper62.BrownianTrajectory
import Capacity.CouplingExtension

/-! Recover the whole innovation sample on a Brownian exit coupling. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set
open scoped NNReal

namespace Capacity.Paper62

private theorem exit_norm_ae {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ f ∂Q, ‖brownianExitPosition (fun t (p : BrownianTrajectory d) => p t) r f‖ = r := by
  have hm := measurable_exitPosition hQ.measurable (fun f => f.continuous) r
  have hs : MeasurableSet {v : Space d | ‖v‖ = r} := measurableSet_eq_fun measurable_norm measurable_const
  apply (ae_map_iff hm.aemeasurable hs).mp
  rw [brownian_exit_position_law hQ hd hr]
  apply (ae_map_iff (by fun_prop) hs).mpr
  exact ae_of_all _ fun θ => by simp [norm_smul, Real.norm_of_nonneg hr]

/-- For any isotropic endpoint, the entire underlying sample has its original law,
its radius is independent of the entire Brownian path, and its endpoint agrees
almost surely with the first sphere exit on that path. -/
theorem isotropic_exit_coupling {d : ℕ} (hd : 0 < d) {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (X : A → Space d) (mX : Measurable X) (hi : OrthogonallyInvariant (ν.map X)) :
    ∃ M : Measure (A × BrownianTrajectory d), IsProbabilityMeasure M ∧ HasLaw Prod.fst ν M ∧
      HasLaw (fun z => (‖X z.1‖, z.2)) ((ν.map (fun a => ‖X a‖)).prod Q) M ∧
      StandardBrownianMotion (fun t (z : A × BrownianTrajectory d) => z.2 t) M ∧
      ∀ᵐ z ∂M, brownianExitPosition (fun t (f : BrownianTrajectory d) => f t) ‖X z.1‖ z.2 = X z.1 := by
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  let E (t : ℝ≥0) (f : BrownianTrajectory d) := f t
  let Y (z : A × BrownianTrajectory d) := brownianExitPosition E ‖X z.1‖ z.2
  have mY : Measurable Y := measurable_random_exitPosition (B := E) (R := fun a => ‖X a‖)
    hQ.measurable (fun f => f.continuous) mX.norm
  have hnorm : ∀ᵐ z ∂ν.prod Q, ‖Y z‖ = ‖X z.1‖ := by
    apply (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := Q) (p := fun z => ‖Y z‖ = ‖X z.1‖)
      (measurableSet_eq_fun mY.norm (mX.norm.comp measurable_fst))).mpr
    apply Filter.Eventually.of_forall
    intro a
    change ∀ᵐ f ∂Q, ‖brownianExitPosition E ‖X a‖ f‖ = ‖X a‖
    exact exit_norm_ae (Q := Q) (r := ‖X a‖) hQ hd (norm_nonneg (X a))
  let J (z : A × BrownianTrajectory d) := (z.2, Y z)
  have mJ : Measurable J := measurable_snd.prodMk mY
  let γ := (ν.prod Q).map J
  let : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_map mJ.aemeasurable
  have hJ : HasLaw J γ (ν.prod Q) := ⟨mJ.aemeasurable,rfl⟩
  have hcommon : ν.map X = γ.map Prod.snd := by
    rw [show γ = (ν.prod Q).map J from rfl,Measure.map_map measurable_snd mJ]
    exact (independent_isotropic_exit_law hQ hd X mX hi).symm
  let M := couplingExtension γ ν X mX
  have hJoint := couplingExtension_joint γ ν X mX hcommon
  let project (z : BrownianTrajectory d × Space d) := (‖z.2‖,z.1)
  have mproj : Measurable project := measurable_snd.norm.prodMk measurable_fst
  have mrad : MeasurePreserving (fun x => ‖X x‖) ν (ν.map (fun x => ‖X x‖)) := ⟨mX.norm,rfl⟩
  have hprod := mrad.prod (MeasurePreserving.id Q)
  have hproject : HasLaw project ((ν.map (fun a => ‖X a‖)).prod Q) γ := by
    refine ⟨mproj.aemeasurable,?_⟩
    rw [show γ = (ν.prod Q).map J from rfl,Measure.map_map mproj mJ]
    have he : project ∘ J =ᵐ[ν.prod Q] Prod.map (fun x => ‖X x‖) id :=
      hnorm.mono fun z h => Prod.ext h rfl
    exact (Measure.map_congr he).trans hprod.map_eq
  have hRad := hproject.comp hJoint
  let ρ := ν.map (fun a => ‖X a‖)
  let : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map mX.norm.aemeasurable
  have hpath : HasLaw (Prod.snd : A × BrownianTrajectory d → _) Q M :=
    (measurePreserving_snd (μ := ρ) (ν := Q)).comp_hasLaw hRad
  refine ⟨M,inferInstance,couplingExtension_fst γ ν X mX,hRad,
    hQ.pullback measurable_snd hpath,?_⟩
  let test (z : BrownianTrajectory d × Space d) := brownianExitPosition E ‖z.2‖ z.1 = z.2
  have mt : Measurable test := measurableSet_setOfPred.mp <| measurableSet_eq_fun
    ((measurable_random_exitPosition hQ.measurable (fun f => f.continuous)
      (measurable_norm (α := Space d))).comp measurable_swap) measurable_snd
  apply (hJoint.ae_iff mt).mpr
  apply (hJ.ae_iff mt).mp
  filter_upwards [hnorm] with z hz
  change brownianExitPosition E ‖Y z‖ z.2 = Y z
  rw [hz]

end Capacity.Paper62
