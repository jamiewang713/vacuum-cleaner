import Paper62.RelaxationBase

/-! The H2 window, quota and integer-radius band of Proposition 4.1. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

def relaxationWindow {d : ℕ} (o : Space d) (R s₀ δ : ℝ) (tr : ℕ → ProtectedQuery d) (u L : ℕ) : Prop :=
  (∀ j < L, ∃ w ∈ ball o (2*R), (tr (u+j)).discovery = some w ∧
    dist (tr (u+j)).center w ≤ 4*max s₀ (⌈R^δ⌉₊:ℝ)) ∧
  min L ⌈0.9*(L:ℝ)+1⌉₊ ≤ ((Finset.range L).filter fun j => ∃ w, (tr (u+j)).discovery = some w ∧
    ∀ s ∈ Icc s₀ R, protectedMass (ball o (4*R)) tr (u+j+1) (ball w s) ≤ ENNReal.ofReal (s^6)).card

theorem relaxedBaseWindow.toRelaxationWindow {d : ℕ} {o : Space d} {R s₀ : ℝ} {tr : ℕ → ProtectedQuery d} {u L : ℕ}
    (h : relaxedBaseWindow o R s₀ tr u L) (δ : ℝ) : relaxationWindow o R s₀ δ tr u L := by
  constructor
  · intro j hj
    obtain ⟨w,hw,hit,jump,_⟩ := h j hj
    exact ⟨w,hw,hit,jump.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))⟩
  · rw [Finset.filter_eq_self.mpr ?_,Finset.card_range]
    · exact min_le_left .. 
    · intro j hj
      obtain ⟨w,_,hit,_,relaxed⟩ := h j (Finset.mem_range.mp hj)
      exact ⟨w,hit,relaxed⟩

/-- H2 for every integer in the initialized band. The entrance exponent
in (3.1) may be any nonnegative value, uniformly in that choice. -/
theorem base_h2.{u,v} :
    ∃ A₀ h₀ : ℝ, 1 ≤ A₀ ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ h α : ℝ, 0 < h → h ≤ 1/4 → 0 < α → 20*α < h₁ → 6*α < h/4 → ∀ᶠ d : ℕ in atTop,
      ∀ (o : Space d) (R : ℕ), Real.exp (2*A₀*d) ≤ R → (R:ℝ) ≤ Real.sqrt (baseHorizon α d)/10 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ {E : Type v} [MeasurableSpace E]
      (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E) (ν : Measure E) [IsProbabilityMeasure ν],
      ∀ a : ℝ, 0 ≤ a →
      let γ := 1/(10*((d:ℝ)+a+1))
      let ε := γ/100
      let δ := ε/(10*((d:ℝ)+1))
      let L := ⌈(R:ℝ)^ε⌉₊
      (ν.prod μ) {z | ∃ u : ℕ, let tr := π.queryTrace z.1 (cfg z.2)
        (tr u).center ∈ ball o (R:ℝ) ∧
        (∀ k < u+L, protectedCount tr k (ball o (R:ℝ)) < ⌈(R:ℝ)^2*(Real.log R)^3⌉₊) ∧
        ¬ relaxationWindow o R (Real.exp (h*d)) δ tr u L} ≤ ENNReal.ofReal (Real.exp (-(Real.log R)^2)) := by
  obtain ⟨A,h₀,hA,hp,all⟩ := relaxation_base.{u,v}
  refine ⟨A,h₀,hA,hp,?_⟩
  intro h₁ hp₁ h₁max h α hh hu hα hαle agap
  filter_upwards [all h₁ hp₁ h₁max h α hh hu hα hαle agap] with d all
  intro o R hR hN Ω _ μ cfg hp hc E _ π ν _ a ha γ ε δ L
  have size : 100*(R:ℝ)^2 ≤ baseHorizon α d := by
    have sq := pow_le_pow_left₀ (show 0 ≤ 10*(R:ℝ) by positivity) (show 10*(R:ℝ) ≤ Real.sqrt (baseHorizon α d) by linarith) 2
    nlinarith only [sq,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (baseHorizon α d))]
  have ep : 0 < ε := by dsimp [ε,γ]; positivity
  have gu : γ ≤ 1 := by
    dsimp only [γ]
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  apply (measure_mono ?_).trans (all o hR size hp hc π ν)
  rintro z ⟨u,start,budget,bad⟩
  exact ⟨ε,ep,by dsimp [ε]; linarith,u,start,budget,fun full => bad (full.toRelaxationWindow δ)⟩

end Capacity.Paper62
