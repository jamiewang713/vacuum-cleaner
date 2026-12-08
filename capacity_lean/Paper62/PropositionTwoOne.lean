import Paper62.PropositionTwoBase
import Paper62.FiniteHorizonCoupling
import Paper62.VectorBrownianExistence

/-! All three assertions of Proposition 2.1 for the unit-intensity
Poisson greedy walk under a common choice of parameters. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Capacity.Paper62

/-- The finite free-walk base, including existence of the coupling.
Each dyadic terminal horizon has one law for all observations through it. -/
theorem proposition_two_one.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
        (hp : UnitPoissonCountLaw μ config),
      letI := hp.completion.isProbabilityMeasure
      let cfg : NullMeasurableSpace Ω μ → Configuration d := config
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      let W := poissonGreedyLaw μ config 0
      W {v | ¬ sparsePositions a (Real.exp (h₁*d)) v N ∨
        ∃ j < N, 1.05*a < dist (v j) (v (j+1))} ≤ .ofReal (Real.exp (-Real.log (4*N)^8)) ∧
      (∀ j : ℕ, d^100 ≤ j → j ≤ N → W {v | ‖v j‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        .ofReal ((j : ℝ)^(-(d : ℝ)/8))) ∧
      (∀ start b l : ℕ, b+l ≤ N → ∀ p : ℝ, 2 ≤ p → p ≤ 100*Real.log (4*N)^2 →
        eLpNorm (intervalJoin cfg start b l) (.ofReal p) (Measure.infinitePi (fun _ : ℕ => μ.completion)) ≤
          .ofReal (36*a*p)) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ N → |Real.sqrt ((∫ v, ‖v m‖^2 ∂W)/m) -
        a*Real.sqrt (Real.Gamma (1+2/(d : ℝ)))| ≤ 3*a*Real.exp (-c*d)) ∧
      ∀ L : ℕ, 2^L ≤ N →
        let β := Real.sqrt ((∫ v, ‖v (2^L)‖^2 ∂W)/(2^L : ℕ))
        ∃ M : Measure (Path d × BrownianTrajectory d), IsProbabilityMeasure M ∧ HasLaw Prod.fst W M ∧
          StandardBrownianMotion (fun t z => z.2 t) M ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 2^L →
          M {z | ∃ j ≤ n, 3000000000000*a*(n : ℝ)^(1/3 : ℝ)*Real.log (2*n)^6 <
            ‖z.1 j-(β/Real.sqrt d) • z.2 (j : ℕ)‖} ≤ .ofReal (6*Real.exp (-(Real.log (2*n))^2)) := by
  obtain ⟨c,h₀,hc,hp₀,A⟩ := proposition_two_one_parts_one_two.{u}
  obtain ⟨h₀',hp₀',H⟩ := finite_horizon_coupling_of_brownian.{u,0}
  refine ⟨c,min h₀ h₀',hc,lt_min hp₀ hp₀',?_⟩
  intro h₁ hh₁ hh α hα hs
  filter_upwards [A h₁ hh₁ (hh.trans (min_le_left ..)) α hα hs,
    H h₁ hh₁ (hh.trans (min_le_right ..)) α hα hs] with d hA hH
  intro Ω _ μ config hp
  obtain ⟨P,B,_,hB⟩ := exists_standard_brownian_motion d
  obtain ⟨h₁',h₂,h₃,h₄⟩ := hA hp
  exact ⟨h₁',h₂,h₃,h₄,hH hp hB⟩

end Capacity.Paper62
