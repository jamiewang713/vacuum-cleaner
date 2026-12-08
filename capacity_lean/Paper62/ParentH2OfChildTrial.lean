import Paper62.ParentSpentReduction
import Paper62.SpentChildUnion

/-! The H2 conclusion of Proposition 7.1 conditional on its single-trial
Brownian comparison. The remaining stochastic input is an estimate at one
observed relaxed landing and has an absolute, dimension-independent price. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem parent_h2_of_child_trial.{u,v} :
    ∃ a h₀ : ℝ, 0<a ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A h p : ℝ, 0<p → p≤1 → 0<α → 20*α<h₁ → 0≤A → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let N := ⌈(R:ℝ)^ε⌉₊
      let L := ⌈(r:ℝ)^ε⌉₊
      let k := ⌈20*(δ⁻¹)^2*Real.log R⌉₊
      let m := ⌈40*(r:ℝ)^2⌉₊
      let H := 2*⌈(R:ℝ)^2/(d:ℝ)^2⌉₊
      let s₀ := Real.exp (h*d)
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ hc : Measurable cfg,
      (∀ j∈Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) T A s₀ ε δ →
      (Real.exp (2*A*d)≤r → 100*r^2<T → ∀ (b : Space d) (τ : ProtectedPolicy d (ball b (4*(r:ℝ))) Unit),
        ((Measure.dirac ()).prod μ) {z | τ.queryTrace z.1 (cfg z.2)∈failedCoreWindow b r s₀ δ L}≤
          ENNReal.ofReal (Real.exp (-(Real.log r)^2))) →
      ∀ (o : Space d), ∃ G : Finset (GridIndex d),
        (∀ x∈closedBall o ((R:ℝ)+4*(r:ℝ)*N), ∃ i∈G, x∈ball (bufferedCubeCenter r i) r) ∧
        (∀ i∈G, ball (bufferedCubeCenter r i) (2*(r:ℝ))⊆closedBall o ((R:ℝ)+(R:ℝ)/d)) ∧
        (G.card:ℝ)≤(1+240*((R:ℝ)/r)*Real.sqrt d)^d ∧
        ∀ {E : Type v} [MeasurableSpace E] (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E) (ν : Measure E) [IsProbabilityMeasure ν],
        (∀ S∈G.powersetCard k, (S : Set (GridIndex d)).Pairwise (fun i j =>
          (r:ℝ)*(Real.log R)^2≤dist (bufferedCubeCenter r i) (bufferedCubeCenter r j)) →
          childTrialAccess S (bufferedCubeCenter r) r s₀ m H p π ν μ hc) →
        (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2)∈failedCoreWindow o R s₀ δ N}≤
          ENNReal.ofReal (Real.exp (-(Real.log R)^2)) := by
  obtain ⟨a,h₀,ap,h0,reduce⟩ := parent_window_spent_reduction.{u,v}
  refine ⟨a,h₀,ap,h0,?_⟩
  intro h₁ h1 small α A h p pp pu pos sep hA hpos gap
  filter_upwards [reduce h₁ h1 small α A h pos sep hA hpos gap,spent_child_union_of_trial ap.le pos pp pu,
    parent_window_scales pos ap.le A,eventually_ge_atTop 25] with d reduce trials scale hd
  intro T beyond R ε δ r N L k m H s₀ Ω _ μ _ cfg poisson hc prior windows earlier o
  obtain ⟨G,cover,doubled,card,window⟩ := reduce T beyond poisson hc prior windows earlier o
  refine ⟨G,cover,doubled,card,?_⟩
  intro E _ π ν _ access
  obtain ⟨dd,ratio,_⟩ := scale T beyond
  change (d:ℝ)^2≤(r:ℝ) at dd
  change 1000*(r:ℝ)≤R at ratio
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have dp : 0<(d:ℝ) := by linarith only [dr]
  have rp : 0<(r:ℝ) := (sq_pos_of_pos dp).trans_le dd
  have Rp : 0<(R:ℝ) := by linarith only [rp,ratio]
  have rd := div_le_div_of_nonneg_left Rp.le (by norm_num : (0:ℝ)<25) dr
  have center i (hi : i∈G) : bufferedCubeCenter r i∈ball o (1.2*(R:ℝ)) := by
    have near := mem_closedBall.mp (doubled i hi (mem_ball_self (by positivity : 0<2*(r:ℝ))))
    exact mem_ball.mpr (by linarith only [near,rd,Rp])
  apply (window π ν).2
  exact trials T beyond hc o G (bufferedCubeCenter r) s₀ card center π ν access

end Capacity.Paper62

