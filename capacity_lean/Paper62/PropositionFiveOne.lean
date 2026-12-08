import Paper62.InductionLocalJoin
import Paper62.InductionReturn

/-! Proposition 5.1 under a common choice of parameters and earlier inputs. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Capacity.Paper62

theorem proposition_five_one.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h K : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 → 0 < K →
      ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d < T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      let ν := poissonGreedyLaw μ cfg 0
      let P := Measure.infinitePi (fun _ : ℕ => μ)
      (∀ j ∈ Finset.Ioc (d^100) (T-1), ν {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      (∀ s p q : ℕ, baseHorizon α d < p+q → p+q ≤ T →
        let n := p+q
        P {w | ∃ j ≤ q, (n:ℝ)^(2*ε) < ‖intervalJoin cfg s p j w‖} ≤
          9*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) ∧
        eLpNorm (intervalJoin cfg s p q) 2 P ≤ ENNReal.ofReal (2*(n:ℝ)^(2*ε))) ∧
      (∀ s u : ℕ, u ≤ T → (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log u →
        P {w | ∃ j ≤ T-u, 2*((u+j:ℕ):ℝ)^(3*ε) < ‖intervalJoin cfg s u j w‖} ≤
          1000*ENNReal.ofReal (Real.exp (-(Real.log u)^2/20))) ∧
      ν {Y | ‖Y T‖ ≤ (T:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((T:ℝ)^10)⁻¹) := by
  obtain ⟨H,hH,ret⟩ := induction_return.{u}
  obtain ⟨G,hG,lag⟩ := induction_local_join.{u}
  refine ⟨min H G,lt_min hH hG,?_⟩
  intro h₁ h₁p small α A B h K hα sep hA hB hh gap hK
  filter_upwards [ret h₁ h₁p (small.trans (min_le_left ..)) α A B h hα sep hA hB hh gap,
    lag h₁ h₁p (small.trans (min_le_right ..)) α h A B K hα sep hh gap hA hB hK,
    induction_join_estimates.{u} hα hA hB hh gap] with d ret lag joins
  intro T above Ω _ μ _ cfg hp hc ε ν P prior windows
  refine ⟨?_,fun s u hu large => lag s u T hu large hp hc prior windows,ret T above hp hc prior windows⟩
  intro s p q beyond stop
  apply joins s p q beyond hp hc _ (windows (p+q) beyond stop)
  intro j hj
  exact prior j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,by have := (Finset.mem_Ioc.mp hj).2; omega⟩)

end Capacity.Paper62
