import Paper62.TestCoefficientReplacement
import Paper62.PropositionTwoOne
import Paper62.FreshSuffixTest
import Paper62.FixedHorizonComparison

/-! Transfer a finite comparison to the limiting diffusion coefficient.
The first slab keeps the short-time bound of Proposition 2.1. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Capacity.Paper62

theorem slab_tail_at_limiting_coefficient {Z : Type*} [MeasurableSpace Z] {d m n : ℕ}
    (hd : 0 < d) (n₂ : 2 ≤ n) (nm : n ≤ m) {a β σ : ℝ} (ha : a ≤ 1/4)
    (diff : |β-Real.sqrt d*σ| ≤ 16*(m:ℝ)^(a-1/2))
    {P : Measure Z} {B : Z → BrownianTrajectory d} (bm : StandardBrownianMotion (fun t w => B w t) P)
    (X : Z → ℕ → Space d) {r : ℝ} {p : ℝ≥0∞}
    (tail : P {w | ∃ j ≤ n, r < ‖X w j-(β/Real.sqrt d) • B w j‖} ≤ p) :
    P {w | ∃ j ≤ n, r+80000*(n:ℝ)^(0.4:ℝ) < ‖X w j-σ • B w j‖} ≤
      p+ENNReal.ofReal (Real.exp (-(Real.log (2*(n:ℝ)))^2)) := by
  have br := test_coefficient_replacement hd n₂ nm ha diff bm
  have root := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd : 0<(d:ℝ))
  rw [mul_div_cancel_left₀ σ root.ne'] at br
  apply (measure_mono ?_).trans ((measure_union_le ..).trans (add_le_add tail br))
  rintro w ⟨j,hj,bad⟩
  by_cases high : r < ‖X w j-(β/Real.sqrt d) • B w j‖
  · exact Or.inl ⟨j,hj,high⟩
  · exact Or.inr ⟨j,hj,by linarith only [bad,le_of_not_gt high,
      norm_sub_le_norm_sub_add_norm_sub (X w j) ((β/Real.sqrt d) • B w j) (σ • B w j)]⟩

theorem first_slab_at_limiting_coefficient.{u} :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ α : ℝ, 0<α → 20*α<h₁ →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      let N := baseHorizon α d
      let β := Real.sqrt ((∫ Y, ‖Y N‖^2 ∂poissonGreedyLaw μ cfg 0)/N)
      ∀ a σ : ℝ, a≤1/4 → |β-Real.sqrt d*σ|≤16*(N:ℝ)^(a-1/2) →
      ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧ StandardBrownianMotion (fun t w => w.2 t) M ∧
        ∀ n : ℕ, 2≤n → n≤N →
          M {w | ∃ j ≤ n, 3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6+
            80000*(n:ℝ)^(0.4:ℝ) < ‖intervalEndpoint cfg 0 j w.1-σ • w.2 j‖} ≤
            ENNReal.ofReal (7*Real.exp (-(Real.log (2*n))^2)) := by
  obtain ⟨_,h₀,_,h0,base⟩ := proposition_two_one.{u}
  refine ⟨h₀,h0,?_⟩
  intro h₁ h1 small α pos sep
  filter_upwards [base h₁ h1 small α pos sep,eventually_ge_atTop 1] with d base hd
  intro Ω _ μ _ cfg hp hc N β a σ ha diff
  obtain ⟨b,pow⟩ := (baseHorizon_spec α d).1.1.1
  change N=2^b at pow
  obtain ⟨Q,prob,walk,br,tests⟩ := (base hp).2.2.2.2 b pow.ge
  let := prob
  obtain ⟨M,hM,stream,bm,joint,_⟩ := fresh_suffix_path_coupling hp hc hd walk br 0
  refine ⟨M,hM,stream,bm,?_⟩
  intro n n₂ nN
  let r := 3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6
  let p := Real.exp (-(Real.log (2*(n:ℝ)))^2)
  let bad := {z : Path d × BrownianTrajectory d | ∃ j ≤ n, r < ‖z.1 j-(β/Real.sqrt d) • z.2 j‖}
  have bound : Q bad ≤ ENNReal.ofReal (6*p) := by
    have t := tests n n₂ (nN.trans pow.le)
    simpa only [← pow] using t
  have localTail : M {w | ∃ j ≤ n, r < ‖intervalEndpoint cfg 0 j w.1-(β/Real.sqrt d) • w.2 j‖} ≤
      ENNReal.ofReal (6*p) := (Measure.le_map_apply joint.aemeasurable bad).trans (joint.map_eq ▸ bound)
  have transfer := slab_tail_at_limiting_coefficient hd n₂ nN ha diff bm
    (fun w j => intervalEndpoint cfg 0 j w.1) localTail
  apply transfer.trans
  rw [← ENNReal.ofReal_add (by dsimp only [p]; positivity) (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by change 6*p+p≤7*p; linarith)

end Capacity.Paper62
