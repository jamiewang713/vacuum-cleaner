import Paper62.InductionLocalJoin
import Paper62.LemmaFiveTwo

/-! The continued-walk comparison at the large entrance scales of Lemma 6.2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Capacity.Paper62

/-- Realize the post-base join and Brownian errors on the same original proposal stream.
The test Brownian motion is independent of the prefix even when the prefix has been selected
for successful entrance up to the cut. -/
theorem entrance_induction_comparison.{u} :
    ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h K : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 → 0 < K →
      ∀ᶠ d : ℕ in atTop, ∀ T S : ℕ, baseHorizon α d < T → 2*S < T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      let N := baseHorizon α d
      (∀ j ∈ Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      ∃ σ ∈ Icc (0.1:ℝ) 0.4, ∀ a : ℕ, a+S ≤ T →
        (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log a →
        ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
          HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
          StandardBrownianMotion (fun t w => w.2 t) M ∧ IndepFun (fun w => fun j : Fin a => w.1 j.val) Prod.snd M ∧
          ∀ u : ℕ, 2 ≤ u → u ≤ S → (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log u →
            M {w | ∃ j ≤ S, 2*((a+j:ℕ):ℝ)^(3*ε) + C*((max u j:ℕ):ℝ)^(0.48:ℝ) <
              dist (intervalEndpoint cfg 0 (a+j) w.1-intervalEndpoint cfg 0 a w.1) (σ • w.2 j)} ≤
              1000*ENNReal.ofReal (Real.exp (-(Real.log a)^2/20)) + ENNReal.ofReal (C*Real.exp (-c*(Real.log u)^2)) := by
  obtain ⟨H,hH,join⟩ := induction_local_join.{u}
  obtain ⟨c,C,J,hc,hC,hJ,test⟩ := lemma_five_two.{u}
  refine ⟨c,C,min H J,hc,hC,lt_min hH hJ,?_⟩
  intro h₁ h₁p bound α A B h K αp gap hA hB hp small hK
  filter_upwards [join h₁ h₁p (bound.trans (min_le_left ..)) α h A B K αp gap hp small hA hB hK,
    test h₁ h₁p (bound.trans (min_le_right ..)) α A B h K αp gap hA hB hp small] with d localBound test
  intro T S big stop Ω _ μ _ cfg poisson mcfg ε N prior win
  obtain ⟨σ,band,test⟩ := test T S big stop poisson mcfg prior win
  refine ⟨σ,band,?_⟩
  intro a full scale
  obtain ⟨M,prob,stream,br,ind,tail⟩ := test a
  refine ⟨M,prob,stream,br,ind,?_⟩
  intro u hu uS scaleU
  let E := {w | ∃ j ≤ T-a, 2*((a+j:ℕ):ℝ)^(3*ε) < ‖intervalJoin cfg 0 a j w‖}
  let F := {w : (ℕ → Ω) × BrownianTrajectory d | ∃ j ≤ S,
    C*((max u j:ℕ):ℝ)^(0.48:ℝ) < ‖intervalEndpoint cfg a j w.1-σ • w.2 j‖}
  have cost := localBound 0 a T (by omega) scale poisson mcfg prior win
  have pull := (Measure.le_map_apply stream.aemeasurable E).trans
    ((congrArg (fun ν => ν E) stream.map_eq).le.trans cost)
  apply le_trans (measure_mono (t:=(Prod.fst ⁻¹' E) ∪ F) ?_)
    ((measure_union_le _ _).trans (add_le_add pull (tail u hu uS scaleU)))
  rintro w ⟨j,hj,far⟩
  by_cases bad : 2*((a+j:ℕ):ℝ)^(3*ε) < ‖intervalJoin cfg 0 a j w.1‖
  · exact Or.inl ⟨j,by omega,bad⟩
  apply Or.inr
  refine ⟨j,hj,?_⟩
  have close := le_of_not_gt bad
  simp only [intervalJoin,zero_add,← dist_eq_norm] at close
  have tri := dist_triangle (intervalEndpoint cfg 0 (a+j) w.1-intervalEndpoint cfg 0 a w.1)
    (intervalEndpoint cfg a j w.1) (σ • w.2 j)
  rw [← dist_eq_norm]
  linarith only [tri,far,close]

end Capacity.Paper62

