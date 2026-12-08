import Paper62.LimitingDiffusion
import Capacity.PoissonLawUniqueness

/-! Fix the physical diffusion coefficient before choosing the underlying
Poisson realization, as required in equations (1.1) and (1.2). -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Capacity.Paper62

theorem poisson_walk_law_unique {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {cfg : Ω → Configuration d} {cfg' : Ω' → Configuration d}
    (first : UnitPoissonCountLaw μ cfg) (second : UnitPoissonCountLaw ν cfg') (w : Space d) :
    poissonGreedyLaw μ cfg w=poissonGreedyLaw ν cfg' w := by
  ext B mB
  simp only [poissonGreedyLaw]
  rw [Measure.map_apply_of_aemeasurable (first.greedyPath_aemeasurable w) mB,
    Measure.map_apply_of_aemeasurable (second.greedyPath_aemeasurable w) mB]
  exact first.configuration_event_probability_eq second (mB.preimage (measurable_greedyPath measurable_id measurable_const))

theorem dimension_diffusion_coefficient :
    ∃ a c h₀ : ℝ, 0<a ∧ 0<c ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ h α : ℝ,
      0<h → 6*h<Real.log 1.02 → 0<α → 20*α<h₁ → 6*α<h/4 →
      ∀ᶠ d : ℕ in atTop, ∃ σ∈Icc (0.1:ℝ) 0.4,
        |d*σ^2/(unitVolumeRadius d^2*Real.Gamma (1+2/(d:ℝ)))-1|≤48*Real.exp (-c*d) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (cfg : Ω → Configuration d), UnitPoissonCountLaw μ cfg →
        let N := baseHorizon α d
        let ε := 1/(1000*((d:ℝ)+a+1))
        let β (m : ℕ) := Real.sqrt ((∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0)/m)
        Tendsto (fun k : ℕ => β (2^k*N)/Real.sqrt d) atTop (𝓝 σ) ∧
        ∀ k : ℕ, |β (2^k*N)-Real.sqrt d*σ|≤16*((2^k*N:ℕ):ℝ)^(2*ε-1/2) := by
  obtain ⟨a,c,h₀,ap,cp,h0,model⟩ := poisson_dyadic_diffusion_limit.{0}
  refine ⟨a,c,h₀,ap,cp,h0,?_⟩
  intro h₁ h1 low h α hp gap pos sep small
  filter_upwards [model h₁ h1 low h α hp gap pos sep small,route_diffusion_interval cp,eventually_ge_atTop 1]
    with d model interval hd
  by_cases has : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (cfg : Ω → Configuration d), UnitPoissonCountLaw μ cfg
  · obtain ⟨Ω₀,mΩ₀,μ₀,cfg₀,P₀⟩ := has
    let := P₀.completion.isProbabilityMeasure
    obtain ⟨σ,band,lim,cal,tail⟩ := model P₀.completion P₀.configuration_measurable_completion
    refine ⟨σ,band,cal,?_⟩
    intro Ω _ μ cfg P N ε β
    have eq := poisson_walk_law_unique P P₀.completion (0:Space d)
    dsimp only [β]
    rw [eq]
    exact ⟨lim,tail⟩
  · let g := Real.Gamma (1+2/(d:ℝ))
    let u := unitVolumeRadius d
    have dp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
    have gp : 0<g := Real.Gamma_pos_of_pos (by positivity)
    have up : 0<u := unitVolumeRadius_pos d
    let l := u*Real.sqrt g
    refine ⟨l/Real.sqrt d,interval l (by change |l-l|≤_; rw [sub_self,abs_zero]; positivity),?_,?_⟩
    · have eq : d*(l/Real.sqrt d)^2/(u^2*g)=1 := by
        dsimp only [l]; rw [div_pow,mul_pow,Real.sq_sqrt dp.le,Real.sq_sqrt gp.le]
        field_simp
      change |d*(l/Real.sqrt d)^2/(u^2*g)-1|≤_
      rw [eq,sub_self,abs_zero]; positivity
    · intro Ω mΩ μ cfg P
      exact (has ⟨Ω,mΩ,μ,cfg,P⟩).elim

end Capacity.Paper62

