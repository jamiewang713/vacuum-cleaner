import Paper62.HeavyBallJumpScales
import Paper62.FreeRelaxedWindows
import Paper62.InductionVariance

/-! The early maximum jump in Proposition 6.3 on the original Poisson law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal
namespace Capacity.Paper62

/-- Below the base horizon use ordinary sparsity. Above it only the earlier protected
core at the index associated to the early prefix is needed. The bound includes the
jump immediately after the last possible source cut. -/
theorem heavy_ball_early_jumps.{u} :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ α A B h K : ℝ,
      0<α → 20*α<h₁ → 0≤A → 0≤B → ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, ∀ s : ℝ, 1≤s →
      let γ := 1/(10*((d:ℝ)+B+1))
      let ε := γ/100
      let δ := ε/(10*((d:ℝ)+1))
      let ℓ := s^γ
      (d:ℝ)^(-K)*Real.exp (α*d)≤Real.log ℓ →
      let tstar := ⌊(1/4096)*s^2/d⌋₊
      tstar+1≤T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      earlierCoreWindows μ cfg (baseHorizon α d) T A (Real.exp (h*d)) ε δ → ∀ v : Space d,
      poissonGreedyLaw μ cfg v {Y | ∃ i≤tstar, ℓ/100<dist (Y i) (Y (i+1))} ≤
        2*ENNReal.ofReal (Real.exp (-(Real.log s)^2/20)) := by
  obtain ⟨H,Hp,base⟩ := ordinary_sparse_jumps_through_base.{u}
  refine ⟨H,Hp,?_⟩
  intro h₁ h1 small α A B h K hα sep hA hB
  filter_upwards [base h₁ h1 small α hα sep,free_windows_of_earlier_h2 hα hA,heavy_ball_jump_scales (h:=h) hα hB K]
    with d sparse windows bounds
  intro T s s1 γ ε δ ℓ cutoff tstar stop Ω _ μ cfg hp hc prior v
  let n := tstar+1
  let b := ⌊Real.sqrt n/30⌋₊
  let E := {Y : Path d | ∃ i≤tstar, ℓ/100<dist (Y i) (Y (i+1))}
  have mE : MeasurableSet E := by
    simp only [E,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply (i+1))))
  obtain ⟨sn,log1,bp,first,later⟩ := bounds s s1 cutoff
  have sPos := zero_lt_one.trans_le s1
  have nPos := sPos.trans_le sn
  have logsn := Real.log_le_log sPos sn
  by_cases finite : n≤baseHorizon α d
  · let N := baseHorizon α d
    let shift := fun (Y : Path d) (j : ℕ) => v+Y j
    have ms : Measurable shift := measurable_pi_lambda _ fun i => measurable_const.add (measurable_pi_apply i)
    change poissonGreedyLaw μ cfg v E ≤ _
    rw [congrFun hp.poissonGreedyLaw_eq_translatedFreshLaw v,translatedFreshLaw,Measure.map_apply ms mE]
    apply (measure_mono ?_).trans ((sparse hp).trans ?_)
    · rintro W ⟨i,hi,bad⟩
      refine Or.inr ⟨i,lt_of_lt_of_le (by dsimp [n]; omega : i<n) finite,?_⟩
      exact first.trans_lt (by simpa only [shift,dist_add_left] using bad)
    · have range : (n:ℝ)≤4*N := by
        have v : (n:ℝ)≤N := by exact_mod_cast finite
        linarith only [v,Nat.cast_nonneg (α:=ℝ) N]
      have logs := logsn.trans (Real.log_le_log nPos range)
      have powers := pow_le_pow_right₀ (log1.trans logs) (by decide : 2≤8)
      have order := pow_le_pow_left₀ (zero_le_one.trans log1) logs 2
      apply (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (show -(Real.log (4*N))^8 ≤ -(Real.log s)^2/20 by
        linarith only [powers,order,sq_nonneg (Real.log s)]))).trans
      exact le_mul_of_one_le_left' (by norm_num)
  · let L := ⌈(b:ℝ)^ε⌉₊
    have gp : γ≤1 := by dsimp only [γ]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α:=ℝ) d]
    have e1 : ε≤1 := by dsimp only [ε]; linarith only [gp]
    have positive : 0<L := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr bp) _)
    have win := windows n (lt_of_not_ge finite) hp hc v (Real.exp (h*d)) ε δ e1 (prior n (lt_of_not_ge finite) stop)
    change poissonGreedyLaw μ cfg v E ≤ _
    rw [poissonGreedyLaw,Measure.map_apply (measurable_greedyPath hc measurable_const) mE]
    apply (measure_mono ?_).trans (win.trans ?_)
    · rintro z ⟨i,hi,bad⟩
      refine ⟨i,by dsimp [n]; omega,fun all => ?_⟩
      have one := all.1 0 positive
      rw [Nat.add_zero] at one
      exact (not_lt_of_ge (one.trans later)) bad
    · apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      linarith only [pow_le_pow_left₀ (zero_le_one.trans log1) logsn 2]

end Capacity.Paper62
