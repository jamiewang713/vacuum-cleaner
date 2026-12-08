import Paper62.InductionJoinTail
import Paper62.LocalJoinScales
import Paper62.LocalJoinDyadic

/-! The local, simultaneous-in-lag comparison of Proposition 5.1. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

/-- At a deterministic cut the full and history-discarded paths use the same
future proposals at every horizon, including the final truncated doubling interval. -/
theorem induction_local_join.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α h A B K : ℝ, 0 < α → 20*α < h₁ → 0 < h → 6*h < Real.log 1.02 → 0 ≤ A → 0 ≤ B → 0 < K →
      ∀ᶠ d : ℕ in atTop, ∀ (start u T : ℕ), u ≤ T → (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log u →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      let δ := ε/(10*(d+1))
      let s₀ := Real.exp (h*d)
      (∀ j ∈ Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      (∀ n : ℕ, baseHorizon α d < n → n ≤ T →
        let b := ⌊Real.sqrt n/30⌋₊
        Real.exp (2*A*d) ≤ b → 100*b^2 < n →
        ∀ (o : Space d) (π : ProtectedPolicy d (ball o (4*(b:ℝ))) (Configuration d))
        (ν : Measure (Configuration d)) [IsProbabilityMeasure ν],
        (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2) ∈ failedCoreWindow o b s₀ δ ⌈(b:ℝ)^ε⌉₊} ≤
          ENNReal.ofReal (Real.exp (-(Real.log b)^2))) →
      (Measure.infinitePi (fun _ : ℕ => μ)) {ω | ∃ j ≤ T-u,
        2*((u+j:ℕ):ℝ)^(3*ε) < ‖intervalJoin cfg start u j ω‖} ≤
        1000*ENNReal.ofReal (Real.exp (-(Real.log u)^2/20)) := by
  obtain ⟨H,hH,base⟩ := base_maximal_join.{u}
  refine ⟨H,hH,?_⟩
  intro h₁ hp₁ hu₁ α h A B K hα ha hh gap hA hB hK
  filter_upwards [base h₁ hp₁ hu₁ α hα ha, induction_maximal_join_tail.{u} hα hA hB hh gap,
    local_base_join_scale hα hK hB,eventually_ge_atTop 1] with d finite join scale hd
  intro start u T cut large Ω _ μ _ cfg hp hc ε δ s₀ h₁' h₂
  have dpos : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have up : 0 < Real.log u := (mul_pos (Real.rpow_pos_of_pos dpos _) (Real.exp_pos _)).trans_le large
  have hu : 2 ≤ u := by
    by_contra! h
    rcases (by omega : u=0 ∨ u=1) with hz | hz <;> simp [hz] at up
  have eps : 0 < ε := by dsimp [ε]; positivity
  have twice : 2*ε ≤ 1 := by
    change 2*(1/(1000*((d:ℝ)+B+1))) ≤ 1
    rw [mul_one_div]
    apply (div_le_one (by positivity)).mpr
    linarith
  apply local_join_from_doubling _ (fun j ω => ‖intervalJoin cfg start u j ω‖) hu cut (a:=2*ε)
    (by positivity) twice (by linarith : 2*ε ≤ 3*ε)
  intro n un nT
  have sum : u+(n-u)=n := by omega
  by_cases beyond : baseHorizon α d < n
  · obtain ⟨v,rfl⟩ : ∃ v, n=u+v := Nat.exists_eq_add_of_le un
    simp only [Nat.add_sub_cancel_left]
    apply join start u v beyond hp hc _ (h₂ (u+v) beyond nT)
    intro j hj
    have le := (Finset.mem_Ioc.mp hj).2
    exact h₁' j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,by omega⟩)
  · have pos : 1 ≤ n := by omega
    have below := le_of_not_gt beyond
    have bnd := finite hp hc start u (n-u) (by simpa only [sum] using pos) (by simpa only [sum] using below)
    simp only [sum] at bnd
    have nlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < u)) (Nat.cast_le.mpr un)
    have absorb := scale n (large.trans nlog)
    apply (measure_mono ?_).trans (bnd.trans ?_)
    · rintro ω ⟨j,hj,bad⟩; exact ⟨j,hj,absorb.trans_lt bad⟩
    · have n1 : (1:ℝ) ≤ n := by exact_mod_cast pos
      have lo := Real.log_nonneg n1
      have le : Real.log n ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (by linarith) (by linarith)
      apply mul_le_mul (by norm_num : (5:ℝ≥0∞)≤9) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) bot_le (by norm_num)
      nlinarith only [pow_le_pow_left₀ lo le 2,sq_nonneg (Real.log n)]

end Capacity.Paper62
