import Paper62.ExitCoupling
import Paper62.IntervalJoin

/-! One fresh Poisson block on the same probability space as its Brownian
exit, retaining the joint distribution of all underlying proposals. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Capacity.Paper62

theorem scaled_intervalEndpoint_isotropic {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d}
    (hP : UnitPoissonCountLaw μ cfg) (hm : Measurable cfg) (hd : 0 < d)
    (a b : ℕ) (c : ℝ) :
    OrthogonallyInvariant ((Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun w => c • intervalEndpoint cfg a b w)) := by
  let ν := poissonGreedyLaw μ cfg 0
  let ev (w : Path d) := c • w b
  have mev : Measurable ev := (measurable_pi_apply b).const_smul c
  have hpath := intervalPath_law hP hm hd a
  change OrthogonallyInvariant ((Measure.infinitePi _).map (ev ∘ intervalPath cfg a))
  rw [← Measure.map_map mev (measurable_intervalPath hm a),hpath]
  intro e
  let rot (w : Path d) (n : ℕ) := e (w n)
  have mrot : Measurable rot := measurable_pi_lambda _ fun n => e.continuous.measurable.comp (measurable_pi_apply n)
  have hr : ν.map rot = ν := by simpa [ν,rot] using hP.poissonGreedyLaw_isometry hd e 0
  change (ν.map ev).map e = ν.map ev
  rw [Measure.map_map e.continuous.measurable mev]
  have hcomm : e ∘ ev = ev ∘ rot := funext fun _ => e.map_smul c _
  rw [hcomm,← Measure.map_map mev mrot,hr]

/-- On the completed count-law model, keep the full iid proposal stream and
embed its normalized b-step endpoint by the first Brownian exit. The sampled
radius and the entire Brownian trajectory have exactly the product law. -/
theorem fresh_block_exit_coupling {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hP : UnitPoissonCountLaw μ cfg)
    (hd : 0 < d) {P : Measure Ξ} {B : ℝ≥0 → Ξ → Space d} (hB : StandardBrownianMotion B P)
    (a b : ℕ) :
    letI := hP.completion.isProbabilityMeasure
    let cfg' : NullMeasurableSpace Ω μ → Configuration d := cfg
    let ν := Measure.infinitePi (fun _ : ℕ => μ.completion)
    let X := intervalEndpoint cfg' a b
    let R (w : ℕ → NullMeasurableSpace Ω μ) := ‖X w‖ / unitVolumeRadius d
    ∃ (Q : Measure (BrownianTrajectory d))
      (M : Measure ((ℕ → NullMeasurableSpace Ω μ) × BrownianTrajectory d)),
      StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q ∧
      IsProbabilityMeasure M ∧ HasLaw Prod.fst ν M ∧
      HasLaw (fun z => (R z.1,z.2)) ((ν.map R).prod Q) M ∧
      StandardBrownianMotion (fun t (z : (ℕ → NullMeasurableSpace Ω μ) × BrownianTrajectory d) => z.2 t) M ∧
      ∀ᵐ z ∂M, brownianExitPosition (fun t (f : BrownianTrajectory d) => f t) (R z.1) z.2 =
        (unitVolumeRadius d)⁻¹ • X z.1 := by
  let := hP.completion.isProbabilityMeasure
  intro cfg' ν X R
  obtain ⟨C,hC,hc,_⟩ := standardBrownian_continuous_version hB
  let F (w : Ξ) : BrownianTrajectory d := ⟨_,hc w⟩
  let Q := P.map F
  have hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q :=
    standardBrownian_trajectory_law hC hc
  have mh : Measurable X := (measurable_pi_apply b).comp
    (measurable_intervalPath (Ω := NullMeasurableSpace Ω μ) (config := cfg')
      hP.configuration_measurable_completion a)
  let c := (unitVolumeRadius d)⁻¹
  have hnorm (w) : ‖c • X w‖ = R w := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (unitVolumeRadius_pos d).le)]
    change (unitVolumeRadius d)⁻¹ * ‖X w‖ = ‖X w‖ / unitVolumeRadius d
    ring
  obtain ⟨M,hM,hν,hR,hG,he⟩ := isotropic_exit_coupling (ν := ν) hd hQ (fun w => c • X w)
    (mh.const_smul c) (scaled_intervalEndpoint_isotropic (Ω := NullMeasurableSpace Ω μ) hP.completion
      hP.configuration_measurable_completion hd a b c)
  simp only [hnorm] at hR he
  exact ⟨Q,M,hQ,hM,hν,hR,hG,he⟩

end Capacity.Paper62
