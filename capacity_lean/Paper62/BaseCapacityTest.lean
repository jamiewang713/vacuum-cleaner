import Paper62.RouteComparison
import Paper62.FreshSuffixTest

/-! The finite-base case of Lemma 5.2 with an independent test on a fresh suffix. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace Capacity.Paper62

theorem base_capacity_test_coupling.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α K : ℝ, 0 < α → 20*α < h₁ → 0 < K → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let N := baseHorizon α d
      let σ := Real.sqrt ((∫ Y, ‖Y N‖^2 ∂poissonGreedyLaw μ cfg 0)/N)/Real.sqrt d
      ∀ s : ℕ, σ ∈ Icc 0.1 0.4 ∧ ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d),
        IsProbabilityMeasure M ∧ HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
        StandardBrownianMotion (fun t w => w.2 t) M ∧ IndepFun (fun w => fun j : Fin s => w.1 j.val) Prod.snd M ∧
        ∀ u S : ℕ, 2 ≤ u → u ≤ S → S ≤ N → (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log u →
          M {w | ∃ j ≤ S, ((max u j:ℕ):ℝ)^(0.48:ℝ) < ‖intervalEndpoint cfg s j w.1-σ • w.2 j‖} ≤
            ENNReal.ofReal (Real.exp (-(Real.log (2*u))^2/4)) := by
  obtain ⟨H,hH,base⟩ := route_coupling_through_base.{u}
  refine ⟨H,hH,?_⟩
  intro h₁ h₁p small α K hα sep hK
  filter_upwards [base h₁ h₁p small α hα sep 1 (by norm_num),
    eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr hα) (show (0:ℝ)<1 by norm_num) (⌈K⌉₊+1),
    eventually_ge_atTop 1] with d base grow hd
  intro Ω _ μ _ cfg hp hc N σ s
  obtain ⟨range,Q,hQ,walk,br,tests⟩ := base hp
  let := hQ
  obtain ⟨M,hM,stream,bm,law,ind⟩ := fresh_suffix_path_coupling hp hc hd walk br s
  refine ⟨range,M,hM,stream,bm,ind,?_⟩
  intro u S hu cut stop large
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have power : (d:ℝ)^K ≤ (d:ℝ)^⌈K⌉₊ := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le d1 (Nat.le_ceil K)
  rw [one_mul,pow_succ,← Real.exp_nat_mul,mul_comm (d:ℝ) α] at grow
  rw [Real.rpow_neg dp.le,inv_mul_eq_div] at large
  have dx : (d:ℝ) ≤ Real.log u := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos dp K)
    apply (mul_le_mul_of_nonneg_left power dp.le).trans
    rw [mul_comm]; exact grow.trans ((div_le_iff₀ (Real.rpow_pos_of_pos dp K)).mp large)
  have test := tests u (by rw [one_mul]; exact (Real.exp_le_exp.mpr dx).trans_eq (Real.exp_log (by exact_mod_cast (by omega : 0<u)))) (cut.trans stop)
  let E := {w : Path d × BrownianTrajectory d | ∃ j ≤ N,
    ((max u j:ℕ):ℝ)^(2/5:ℝ) < ‖w.1 j-σ • w.2 j‖}
  have transfer : M ((fun w => (intervalPath cfg s w.1,w.2)) ⁻¹' E) ≤ Q E :=
    (Measure.le_map_apply law.aemeasurable _).trans (by rw [law.map_eq])
  apply (measure_mono ?_).trans (transfer.trans test)
  rintro w ⟨j,hj,far⟩
  have large' : (1:ℝ) ≤ (max u j:ℕ) := by exact_mod_cast (show 1 ≤ max u j from (by omega : 1 ≤ u).trans (le_max_left ..))
  exact ⟨j,hj.trans stop,(Real.rpow_le_rpow_of_exponent_le large' (by norm_num : (2/5:ℝ)≤0.48)).trans_lt far⟩

end Capacity.Paper62
