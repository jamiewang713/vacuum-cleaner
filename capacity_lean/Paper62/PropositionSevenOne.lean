import Paper62.ChildTrialFreshEscape
import Paper62.ChildTrialAccess
import Paper62.ParentH2OfChildTrial

/-! Proposition 7.1 on the original protected play, for every parent
index above the base and under the earlier H1 and H2 estimates. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Classical
namespace Capacity.Paper62

theorem proposition_seven_one.{u,v} :
    ∃ a h₀ : ℝ, 0<a ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let N := ⌈(R:ℝ)^ε⌉₊
      let L := ⌈(r:ℝ)^ε⌉₊
      let s₀ := Real.exp (h*d)
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ hc : Measurable cfg,
      (∀ j∈Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) T A s₀ ε δ →
      (Real.exp (2*A*d)≤r → 100*r^2<T → ∀ (b : Space d) (τ : ProtectedPolicy d (ball b (4*(r:ℝ))) Unit),
        ((Measure.dirac ()).prod μ) {z | τ.queryTrace z.1 (cfg z.2)∈failedCoreWindow b r s₀ δ L}≤
          ENNReal.ofReal (Real.exp (-(Real.log r)^2))) →
      ∀ (o : Space d) {E : Type v} [MeasurableSpace E] (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E)
        (ν : Measure E) [IsProbabilityMeasure ν],
      (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2)∈failedCoreWindow o R s₀ δ N}≤
        ENNReal.ofReal (Real.exp (-(Real.log R)^2)) := by
  obtain ⟨a,hP,ap,hPp,parent⟩ := parent_h2_of_child_trial.{u,v}
  obtain ⟨p,hF,pp,pu,hFp,trial⟩ := child_trial_fresh_escape.{u,v}
  refine ⟨a,min hP hF,ap,lt_min hPp hFp,?_⟩
  intro h₁ h1 low α A h pos sep hA hpos gap
  filter_upwards [parent h₁ h1 (low.trans (min_le_left ..)) α A h p pp pu pos sep hA hpos gap,
    trial h₁ h1 (low.trans (min_le_right ..)) α A a h pos sep hA ap.le hpos gap,
    parent_window_scales pos ap.le A,eventually_ge_atTop 25] with d parent fresh scales hd
  intro T beyond R ε δ r N L s₀ Ω _ μ _ cfg poisson hc prior windows earlier o E _ π ν _
  obtain ⟨G,_,inside,_,H2⟩ := parent T beyond poisson hc prior windows earlier o
  have dd := (scales T beyond).1
  change (d:ℝ)^2≤(r:ℝ) at dd
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have rp : 0<(r:ℝ) := (sq_pos_of_pos (by linarith only [dr] : 0<(d:ℝ))).trans_le dd
  apply H2 π ν
  intro S sel separated
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp sel
  apply child_trial_access_of_escapes poisson hc (by omega) S (bufferedCubeCenter r) o R r s₀ _ _ (Nat.ceil_pos.mpr (by positivity)) p π ν
  intro e q n w i hi near tr hit relax
  exact fresh T beyond poisson hc prior windows S (bufferedCubeCenter r) i card
    (fun j hj ne => separated hi hj ne.symm) o w (mem_closedBall.mp (inside i (sub hi) near))
    (mem_ball.mp near).le π e q n hit relax

end Capacity.Paper62

