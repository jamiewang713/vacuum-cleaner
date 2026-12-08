import Paper62.OrdinaryVariance

/-! The first two assertions of Proposition 2.1 with one parameter choice. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- Proposition 2.1(1) and (2). The ordinary marginal works for every
unit Poisson count law. The shared interval joins use its measurable
configuration representation on the completed innovation space. -/
theorem proposition_two_one_parts_one_two.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
        (hp : UnitPoissonCountLaw μ config),
      letI := hp.completion.isProbabilityMeasure
      let cfg : NullMeasurableSpace Ω μ → Configuration d := config
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      let law := poissonGreedyLaw μ config 0
      law {v | ¬sparsePositions a (Real.exp (h₁*d)) v N ∨
        ∃ j < N, 1.05*a < dist (v j) (v (j+1))} ≤ ENNReal.ofReal (Real.exp (-Real.log (4*N)^8)) ∧
      (∀ j : ℕ, d^100 ≤ j → j ≤ N → law {v | ‖v j‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal ((j : ℝ)^(-(d : ℝ)/8))) ∧
      (∀ start b l : ℕ, b+l ≤ N → ∀ p : ℝ, 2 ≤ p → p ≤ 100*Real.log (4*N)^2 →
        eLpNorm (intervalJoin cfg start b l) (ENNReal.ofReal p) (Measure.infinitePi (fun _ : ℕ => μ.completion)) ≤
          ENNReal.ofReal (36*a*p)) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ N → |Real.sqrt ((∫ v, ‖v m‖^2 ∂law)/m) -
        a*Real.sqrt (Real.Gamma (1+2/(d : ℝ)))| ≤ 3*a*Real.exp (-c*d)) := by
  obtain ⟨hs,hps,hsp⟩ := ordinary_sparse_jumps_through_base.{u}
  obtain ⟨hr,hpr,hret⟩ := ordinary_return_through_base.{u}
  obtain ⟨hj,hpj,hjoin⟩ := ordinary_join_Lp_through_base.{u}
  obtain ⟨c,hv,hc,hpv,hvar⟩ := ordinary_diffusion_coefficient_through_base.{u}
  refine ⟨c,min (min hs hr) (min hj hv),hc,lt_min (lt_min hps hpr) (lt_min hpj hpv),?_⟩
  intro h₁ hp₁ hh α hα hhα
  have hh₁ := hh.trans (min_le_left ..)
  have hh₂ := hh.trans (min_le_right ..)
  filter_upwards [hsp h₁ hp₁ (hh₁.trans (min_le_left ..)) α hα hhα,
    hret h₁ hp₁ (hh₁.trans (min_le_right ..)) α hα hhα,
    hjoin h₁ hp₁ (hh₂.trans (min_le_left ..)) α hα hhα,
    hvar h₁ hp₁ (hh₂.trans (min_le_right ..)) α hα hhα] with d hsp hret hjoin hvar
  intro Ω _ μ config hp
  let := hp.completion.isProbabilityMeasure
  refine ⟨hsp hp,?_,hjoin hp.completion hp.configuration_measurable_completion,hvar hp⟩
  intro j hj hjN
  simpa only [mem_closedBall,dist_zero_right] using hret hp j hj hjN 0

end Capacity.Paper62
