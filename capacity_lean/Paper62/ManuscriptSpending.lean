import Paper62.AllScaleInduction

/-! The cumulative spending time and the exact inclusive window cutoff in H2. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace Capacity.Paper62

/-- The first completed query at which the cumulative count in the core
reaches its quota. If the quota is never reached this infimum is ⊤. -/
def spendingTime {d : ℕ} (o : Space d) (R : ℝ) (tr : ℕ → ProtectedQuery d) : WithTop ℕ :=
  ⨅ k : ℕ, ⨅ (_ : ⌈R^2 * (Real.log R)^3⌉₊ ≤ protectedCount tr k (ball o R)), (k : WithTop ℕ)

/-- A window may include the discovery that spends the quota. -/
theorem le_spendingTime_iff {d : ℕ} (o : Space d) (R : ℝ) (tr : ℕ → ProtectedQuery d) (t : ℕ) :
    (t : WithTop ℕ) ≤ spendingTime o R tr ↔
      ∀ k < t, protectedCount tr k (ball o R) < ⌈R^2 * (Real.log R)^3⌉₊ := by
  simp only [spendingTime, le_iInf_iff]
  constructor
  · intro h k kt
    exact lt_of_not_ge (fun reached => kt.not_ge (by exact_mod_cast h k reached))
  · intro h k reached
    have ht : t ≤ k := le_of_not_gt (fun kt => reached.not_gt (h k kt))
    exact_mod_cast ht

def failedSpendingWindow {d : ℕ} (o : Space d) (R s₀ δ : ℝ) (L : ℕ) : Set (ℕ → ProtectedQuery d) :=
  {tr | ∃ u : ℕ, (tr u).center ∈ ball o R ∧ ((u+L : ℕ) : WithTop ℕ) ≤ spendingTime o R tr ∧
    ¬ relaxationWindow o R s₀ δ tr u L}

theorem failedSpendingWindow_eq {d : ℕ} (o : Space d) (R s₀ δ : ℝ) (L : ℕ) :
    failedSpendingWindow o R s₀ δ L = failedCoreWindow o R s₀ δ L := by
  simp only [failedSpendingWindow, failedCoreWindow, le_spendingTime_iff]

/-- The simultaneous induction with the manuscript's spending-time formulation. -/
theorem all_scale_return_and_spending_windows.{u,v} :
    ∃ A a h₀ : ℝ, 1≤A ∧ 0<a ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ h α : ℝ,
      0<h → 6*h<Real.log 1.02 → 0<α → 20*α<h₁ → 6*α<h/4 →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ n : ℕ, d^100≤n → poissonGreedyLaw μ cfg 0 {Y | ‖Y n‖≤(n:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((n:ℝ)^10)⁻¹)) ∧
      ∀ R : ℕ, Real.exp (2*A*d)≤R → ∀ (o : Space d) {E : Type v} [MeasurableSpace E]
        (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E) (ν : Measure E) [IsProbabilityMeasure ν],
        let ε := (1/(10*((d:ℝ)+a+1)))/100
        (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2)∈failedSpendingWindow o R (Real.exp (h*d))
          (ε/(10*((d:ℝ)+1))) ⌈(R:ℝ)^ε⌉₊}≤ENNReal.ofReal (Real.exp (-(Real.log R)^2)) := by
  simpa only [failedSpendingWindow_eq] using all_scale_return_and_windows.{u,v}

end Capacity.Paper62
