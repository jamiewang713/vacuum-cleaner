import Paper62.FreshSuffixTest

/-! Transferring a comparison on a realized proposal stream to every deterministic fresh suffix. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Capacity.Paper62

theorem fresh_test_transfer {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (hc : Measurable cfg) (hd : 0 < d) {Q : Measure ((ℕ → Ω) × BrownianTrajectory d)} [IsProbabilityMeasure Q]
    (stream : HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) Q)
    (br : StandardBrownianMotion (fun t w => w.2 t) Q) (s : ℕ) :
    ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
      HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
      StandardBrownianMotion (fun t w => w.2 t) M ∧ IndepFun (fun w => fun j : Fin s => w.1 j.val) Prod.snd M ∧
      ∀ (σ : ℝ) (R : ℕ → ℝ) (S : ℕ),
        M {w | ∃ j ≤ S, R j < ‖intervalEndpoint cfg s j w.1-σ • w.2 j‖} =
        Q {w | ∃ j ≤ S, R j < ‖intervalEndpoint cfg 0 j w.1-σ • w.2 j‖} := by
  let φ (w : (ℕ → Ω) × BrownianTrajectory d) := (intervalPath cfg 0 w.1,w.2)
  have mφ : Measurable φ := ((measurable_intervalPath hc 0).comp measurable_fst).prodMk measurable_snd
  let ν := Q.map φ
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map mφ.aemeasurable
  have walk : HasLaw Prod.fst (poissonGreedyLaw μ cfg 0) ν := by
    refine ⟨measurable_fst.aemeasurable,?_⟩
    rw [show ν=Q.map φ from rfl,Measure.map_map measurable_fst mφ]
    change Q.map ((intervalPath cfg 0) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_intervalPath hc 0) measurable_fst,stream.map_eq,intervalPath_law hp hc hd]
  have second : HasLaw Prod.snd (Q.map Prod.snd) ν :=
    ⟨measurable_snd.aemeasurable,Measure.map_map measurable_snd mφ⟩
  have brown := (standardBrownian_trajectory_law br (fun z => z.2.continuous)).pullback measurable_snd second
  obtain ⟨M,hM,stream',br',joint,ind⟩ := fresh_suffix_path_coupling hp hc hd walk brown s
  refine ⟨M,hM,stream',br',ind,?_⟩
  intro σ R S
  let bad := {z : Path d × BrownianTrajectory d | ∃ j ≤ S, R j < ‖z.1 j-σ • z.2 j‖}
  have meas : MeasurableSet bad := by
    rw [show bad = ⋃ j : ℕ, ⋃ (_ : j ≤ S), {z : Path d × BrownianTrajectory d | R j < ‖z.1 j-σ • z.2 j‖} by ext; simp [bad]]
    apply MeasurableSet.iUnion; intro j; apply MeasurableSet.iUnion; intro _
    have mY : Measurable (fun z : Path d × BrownianTrajectory d => z.1 j) := (measurable_pi_apply j).comp measurable_fst
    have mB : Measurable (fun z : Path d × BrownianTrajectory d => z.2 j) := (measurable_trajectory_eval j).comp measurable_snd
    exact measurableSet_lt measurable_const (mY.sub (mB.const_smul σ)).norm
  change M ((fun w => (intervalPath cfg s w.1,w.2)) ⁻¹' bad) = Q (φ ⁻¹' bad)
  rw [← Measure.map_apply_of_aemeasurable joint.aemeasurable meas,joint.map_eq,← Measure.map_apply mφ meas]

end Capacity.Paper62
