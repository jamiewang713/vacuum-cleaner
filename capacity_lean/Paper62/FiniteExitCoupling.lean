import Paper62.SuccessiveSphereExits
import Capacity.CouplingExtension

/-! Match a full innovation sample to the successive Brownian exits, by
disintegration on the vector of block endpoints. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Capacity.Paper62

private theorem match_observables {A D E : Type*} [MeasurableSpace A] [MeasurableSpace D]
    [StandardBorelSpace D] [MeasurableSpace E] [MeasurableEq E]
    {ν : Measure A} {P : Measure D} [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    {X : A → E} {Y : D → E} (mX : Measurable X) (mY : Measurable Y) (h : ν.map X = P.map Y) :
    ∃ M : Measure (A × D), IsProbabilityMeasure M ∧ HasLaw Prod.fst ν M ∧ HasLaw Prod.snd P M ∧
      ∀ᵐ z ∂M, Y z.2 = X z.1 := by
  let := nonempty_of_isProbabilityMeasure P
  let J (w : D) := (w,Y w)
  have mJ : Measurable J := measurable_id.prodMk mY
  let γ := P.map J
  let : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_map mJ.aemeasurable
  have hJ : HasLaw J γ P := ⟨mJ.aemeasurable,rfl⟩
  have hcommon : ν.map X = γ.map Prod.snd := by
    rw [show γ = P.map J from rfl,Measure.map_map measurable_snd mJ]
    exact h
  let M := couplingExtension γ ν X mX
  have hJoint := couplingExtension_joint γ ν X mX hcommon
  have hfirst : HasLaw Prod.fst P γ := by
    refine ⟨measurable_fst.aemeasurable,?_⟩
    rw [show γ = P.map J from rfl,Measure.map_map measurable_fst mJ]
    exact Measure.map_id
  refine ⟨M,inferInstance,couplingExtension_fst γ ν X mX,hfirst.comp hJoint,?_⟩
  let test (z : D × E) := Y z.1 = z.2
  have mt : Measurable test := measurableSet_setOfPred.mp (measurableSet_eq_fun (mY.comp measurable_fst) measurable_snd)
  exact (hJoint.ae_iff mt).mpr ((hJ.ae_iff mt).mp (ae_of_all P fun _ => rfl))

/-- Draw k auxiliary independent endpoints, use just their norms as radii,
and record the successive exits on the single supplied trajectory. -/
def sampledSphereExitRecords {d k : ℕ} (z : (Fin k → Space d) × BrownianTrajectory d) : Fin k → SphereExitRecord d :=
  (successiveSphereExits k (fun i => ‖z.1 i‖) z.2).1

def singleExitRecordLaw {d : ℕ} (ξ : Measure (Space d)) (Q : Measure (BrownianTrajectory d)) :=
  (ξ.prod Q).map (fun z => sphereExitRecord ‖z.1‖ z.2)

/-- Recover any original innovation sample whose endpoint vector has the
specified iid isotropic law. The auxiliary draws are independent of the
Brownian path, and every original endpoint is matched on that same path. -/
theorem finite_isotropic_exit_coupling {d k : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) (hd : 0 < d)
    {ξ : Measure (Space d)} [IsProbabilityMeasure ξ] (hi : OrthogonallyInvariant ξ)
    {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    (X : A → Fin k → Space d) (mX : Measurable X) (hX : ν.map X = Measure.pi (fun _ => ξ)) :
    ∃ M : Measure (A × ((Fin k → Space d) × BrownianTrajectory d)), IsProbabilityMeasure M ∧
      HasLaw Prod.fst ν M ∧ HasLaw Prod.snd ((Measure.pi (fun _ => ξ)).prod Q) M ∧
      HasLaw (fun z => sampledSphereExitRecords z.2) (Measure.pi (fun _ => singleExitRecordLaw ξ Q)) M ∧
      ∀ᵐ z ∂M, ∀ i, (sampledSphereExitRecords z.2 i).2.2 = X z.1 i := by
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  let η := singleExitRecordLaw ξ Q
  let P := (Measure.pi (fun _ : Fin k => ξ)).prod Q
  have hstep : Measurable (fun z : Space d × BrownianTrajectory d => sphereExitStep ‖z.1‖ z.2) :=
    measurable_sphereExitStep.comp (measurable_fst.norm.prodMk measurable_snd)
  have mr : Measurable (fun z : Space d × BrownianTrajectory d => sphereExitRecord ‖z.1‖ z.2) := hstep.fst
  let : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map mr.aemeasurable
  have hrun := successive_sphere_exit_law (ν := ξ) hQ hd (fun v => ‖v‖) measurable_norm norm_nonneg k
  have hrec : HasLaw sampledSphereExitRecords (Measure.pi (fun _ : Fin k => η)) P :=
    (measurePreserving_fst (μ := Measure.pi (fun _ : Fin k => η)) (ν := Q)).comp_hasLaw hrun.hasLaw
  have mrec : Measurable (sampledSphereExitRecords (d := d) (k := k)) := hrun.measurable.fst
  let pos (m : SphereExitRecord d) := m.2.2
  have mp : Measurable pos := measurable_snd.comp measurable_snd
  have hp : MeasurePreserving pos η ξ := by
    refine ⟨mp,?_⟩
    change ((ξ.prod Q).map (fun z => sphereExitRecord ‖z.1‖ z.2)).map pos = ξ
    rw [Measure.map_map mp mr]
    have h := independent_isotropic_exit_law (ν := ξ) hQ hd id measurable_id (by simpa using hi)
    simpa only [Measure.map_id,id_eq,Function.comp_def,sphereExitRecord,pos] using h
  have hv := measurePreserving_pi (fun _ : Fin k => η) (fun _ => ξ) (fun _ => hp)
  let Y (z : (Fin k → Space d) × BrownianTrajectory d) (i : Fin k) := pos (sampledSphereExitRecords z i)
  have mY : Measurable Y := hv.measurable.comp mrec
  have hY : HasLaw Y (Measure.pi (fun _ => ξ)) P := hv.comp_hasLaw hrec
  obtain ⟨M,hM,hν,hP,he⟩ := match_observables mX mY (hX.trans hY.map_eq.symm)
  exact ⟨M,hM,hν,hP,hrec.comp hP,he.mono fun _ h i => congrFun h i⟩

end Capacity.Paper62
