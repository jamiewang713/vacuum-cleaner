import Paper62.FreeWindowNet
import Paper62.FreeWindowCost

/-! The all-scale windows in the opening paragraph of the proof of Proposition 5.1. -/
noncomputable section
open MeasureTheory Metric Filter
open scoped ENNReal
namespace Capacity.Paper62

/-- At the earlier time index, the induction's floor gives exactly the chosen core radius. -/
theorem free_core_index_radius (b : ℕ) : ⌊Real.sqrt ((100*b^2:ℕ):ℝ)/10⌋₊ = b := by
  have sq : ((100*b^2:ℕ):ℝ) = (10*(b:ℝ))^2 := by push_cast; ring
  rw [sq,Real.sqrt_sq (by positivity),show 10*(b:ℝ)/10=b by ring,Nat.floor_natCast]

/-- Earlier H2 at index 100 b² yields all ordinary windows through n, including
their full continuations and every large-radius test, with absolute tail constants. -/
theorem free_windows_of_earlier_h2 {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
    UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ (start : Space d) (s₀ ε δ : ℝ), ε ≤ 1 →
    let b := ⌊Real.sqrt n/30⌋₊
    let L := ⌈(b:ℝ)^ε⌉₊
    (Real.exp (2*A*d) ≤ b → 100*b^2 < n →
      ∀ (o : Space d) (π : ProtectedPolicy d (ball o (4*(b:ℝ))) (Configuration d))
      (ν : Measure (Configuration d)) [IsProbabilityMeasure ν],
      (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2) ∈ failedCoreWindow o b s₀ δ L} ≤
        ENNReal.ofReal (Real.exp (-(Real.log b)^2))) →
    μ {z | ∃ u ≤ n, ¬ freeRelaxationWindow (greedyPath (cfg z).1 start) b s₀ δ u L} ≤
      2*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) := by
  filter_upwards [free_window_log_size hα A hA,eventually_ge_atTop 25] with d size hd
  intro n hn Ω _ μ cfg hp hc start s₀ ε δ hε b L prior
  obtain ⟨one,idx,low,logs,budget,growth,len⟩ := free_window_scales (by omega : 1 ≤ d) hA (size n hn)
  have nx : 1000*((d:ℝ)+1) ≤ Real.log n := by
    nlinarith only [size n hn,hA,mul_nonneg hA (Nat.cast_nonneg (α:=ℝ) d)]
  have length : L ≤ n := len ε hε
  apply (free_windows_net_bound hp hc hd start (N:=2*n) (n:=n) (L:=L) (b:=(b:ℝ)) (s₀:=s₀) (δ:=δ) one
    (by omega) budget (by push_cast; convert growth using 1; ring)
    (ENNReal.ofReal (Real.exp (-(Real.log b)^2))) (prior low idx)).trans
  exact free_window_exception_cost (by omega : 1 ≤ d) one nx logs

/-- On the part of the induction range whose core index is initialized, the full
window estimate follows on the Poisson model from Proposition 4.1. -/
theorem free_windows_initialized.{u} :
    ∃ A₀ h₀ : ℝ, 1 ≤ A₀ ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ h α : ℝ, 0 < h → h ≤ 1/4 → 0 < α → 20*α < h₁ → 6*α < h/4 → ∀ᶠ d : ℕ in atTop,
      ∀ n : ℕ, baseHorizon α d < n →
      let b := ⌊Real.sqrt n/30⌋₊
      100*b^2 ≤ baseHorizon α d →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ (start : Space d) (a : ℝ), 0 ≤ a →
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let L := ⌈(b:ℝ)^ε⌉₊
      μ {z | ∃ u ≤ n, ¬ freeRelaxationWindow (greedyPath (cfg z).1 start) b (Real.exp (h*d)) δ u L} ≤
        2*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) := by
  obtain ⟨A,H,hA,hH,base⟩ := base_h2.{u,0}
  refine ⟨A,H,hA,hH,?_⟩
  intro h₁ hp₁ hu₁ h α hh hu hα hα₁ hα₂
  filter_upwards [base h₁ hp₁ hu₁ h α hh hu hα hα₁ hα₂,
    free_windows_of_earlier_h2.{u} hα (zero_le_one.trans hA)] with d run windows
  intro n hn b initialized Ω _ μ cfg hp hc start a ha ε δ L
  have γ : 1/(10*((d:ℝ)+a+1)) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  apply windows n hn hp hc start _ ε δ (by dsimp [ε]; linarith)
  intro low _ o π ν _
  have high : (b:ℝ) ≤ Real.sqrt (baseHorizon α d)/10 := by
    have hsq : 100*(b:ℝ)^2 ≤ baseHorizon α d := by exact_mod_cast initialized
    have sq : 10*(b:ℝ) ≤ Real.sqrt (baseHorizon α d) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith only [hsq])
    linarith
  exact run o b low high hp hc π ν a ha

end Capacity.Paper62
