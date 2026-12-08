import Paper62.FreshBlockEmbedding

/-! The finite block embedding in the normalized coordinates of Section 2.3. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal Function
namespace Capacity.Paper62

/-- Embed all k consecutive fresh b-step endpoints at once. The coupling
keeps the full iid Poisson proposal stream. Each prefix sum equals the
Brownian position at its random clock, and all records have the iid law. -/
theorem fresh_blocks_exit_embedding {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    {P : Measure Ξ} {B : ℝ≥0 → Ξ → Space d} (hB : StandardBrownianMotion B P) (a b k : ℕ) :
    letI := hp.completion.isProbabilityMeasure
    let cfg' : NullMeasurableSpace Ω μ → Configuration d := cfg
    let ν := Measure.infinitePi (fun _ : ℕ => μ.completion)
    let c := (unitVolumeRadius d)⁻¹
    let ξ := (poissonGreedyLaw μ cfg 0).map (fun w => c • w b)
    let X (w : ℕ → NullMeasurableSpace Ω μ) (i : Fin k) := c • intervalEndpoint cfg' (a+i.val*b) b w
    ∃ (Q : Measure (BrownianTrajectory d))
      (M : Measure ((ℕ → NullMeasurableSpace Ω μ) × ((Fin k → Space d) × BrownianTrajectory d))),
      StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q ∧ IsProbabilityMeasure M ∧
      HasLaw Prod.fst ν M ∧ HasLaw Prod.snd ((Measure.pi (fun _ => ξ)).prod Q) M ∧
      StandardBrownianMotion (fun t z => z.2.2 t) M ∧
      HasLaw (fun z => sampledSphereExitRecords z.2) (Measure.pi (fun _ => singleExitRecordLaw ξ Q)) M ∧
      ∀ᵐ z ∂M, (∀ i, (sampledSphereExitRecords z.2 i).2.2 = X z.1 i) ∧
        ∀ j : ℕ, exitPrefixSum (X z.1) j =
          (Real.sqrt d)⁻¹ • z.2.2 (exitPrefixSum (fun i => (sampledSphereExitRecords z.2 i).2.1) j) := by
  let := hp.completion.isProbabilityMeasure
  have embed := fresh_blocks_embedding_on_stream (Ω:=NullMeasurableSpace Ω μ) hp.completion
    hp.configuration_measurable_completion hd hB a b k (unitVolumeRadius d)⁻¹
  dsimp only at embed
  rwa [hp.poissonGreedyLaw_completion] at embed

end Capacity.Paper62
