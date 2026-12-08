import Paper62.InductionGridComparison
import Paper62.FixedGridBudget
import Paper62.SlabDiffusion

/-! The finite-horizon comparison before the change of dyadic coefficient. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

theorem induction_rounded_block_comparison.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      ∀ s : ℕ, let b : ℕ := 2^⌊(3/4)*(Real.log n/Real.log 2)⌋₊
      let V := ∫ Y, ‖Y b‖^2 ∂poissonGreedyLaw μ cfg 0
      let σ := Real.sqrt (V/b)/Real.sqrt d
      σ ∈ Icc 0.1 0.4 ∧ ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
        StandardBrownianMotion (fun t w => w.2 t) M ∧
        M {w | ∃ j ≤ n, (n:ℝ)^(0.45:ℝ) < ‖intervalEndpoint cfg s j w.1-σ • w.2 j‖} ≤
          ENNReal.ofReal (321*Real.exp (-(Real.log n)^2/32000)) := by
  obtain ⟨H,hH,grid⟩ := induction_grid_comparison.{u}
  obtain ⟨c,G,_,hG,variance⟩ := induction_variance_estimates.{u}
  refine ⟨min H G,lt_min hH hG,?_⟩
  intro h₁ h₁p small α A B h hα sep hA hB hh gap
  filter_upwards [grid h₁ h₁p (small.trans (min_le_left ..)) α A B h hα sep hA hB hh gap,
    variance h₁ h₁p (small.trans (min_le_right ..)) α A B h hα sep hA hB hh gap,
    fixed_grid_spatial_budget hα,free_window_log_size hα (10^9) (by positivity),eventually_ge_atTop 1] with d grid variance budget size hd
  intro n hn Ω _ μ _ cfg hp hc ε prior windows s b V σ
  have big : 10^12*((d:ℝ)+1) ≤ Real.log n := by nlinarith only [size n hn,Nat.cast_nonneg (α:=ℝ) d]
  have bn := (induction_block_scales hd big).2.1
  change b ≤ n at bn
  have bp : 0 < b := Nat.two_pow_pos _
  have est := variance n hp hc prior windows
  have range : σ ∈ Icc 0.1 0.4 := (est.2.1 b bp bn).2
  refine ⟨range,?_⟩
  have amax : 2*ε ≤ 1/500 := by
    dsimp only [ε]; rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  have space := budget n hn amax (est.2.2 b bn)
  obtain ⟨M,hM,stream,br,compare⟩ := grid n hn hp hc prior windows s
  let := hM
  let β : ℝ≥0 := ⟨Real.sqrt (V/b),Real.sqrt_nonneg _⟩
  have sig : σ=(β:ℝ)/Real.sqrt d := rfl
  have βp : 0 < β := by
    have h : 0 < σ := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.1) range.1
    rw [sig] at h
    exact (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))).mp h
  have βsq : β^2=V.toNNReal/b := by
    apply NNReal.eq
    rw [NNReal.coe_pow,NNReal.coe_div,Real.coe_toNNReal _ (show 0 ≤ V from integral_nonneg fun _ => sq_nonneg _),NNReal.coe_natCast]
    exact Real.sq_sqrt (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _))
  let Z := (ℕ → Ω) × BrownianTrajectory d
  let F (w : Z) : BrownianTrajectory d := ⟨fun t => (β:ℝ)⁻¹ • w.2 (β^2*t),
    (w.2.continuous.comp (show Continuous (fun t : ℝ≥0 => β^2*t) from continuous_const.mul continuous_id)).const_smul (β:ℝ)⁻¹⟩
  have hF : StandardBrownianMotion (fun t w => F w t) M := standardBrownian_diffusion_rescale br βp
  let π (w : Z) := (w.1,F w)
  have mπ : Measurable π := measurable_fst.prodMk (measurable_trajectory hF.measurable)
  have hf : HasLaw (Prod.snd : Z → BrownianTrajectory d) (M.map F) (M.map π) :=
    ⟨measurable_snd.aemeasurable,Measure.map_map measurable_snd mπ⟩
  refine ⟨M.map π,Measure.isProbabilityMeasure_map mπ.aemeasurable,
    ⟨measurable_fst.aemeasurable,(Measure.map_map measurable_fst mπ).trans stream.map_eq⟩,
    (standardBrownian_trajectory_law hF (fun w => (F w).continuous)).pullback measurable_snd hf,?_⟩
  let bad := {w : Z | ∃ j ≤ n, (n:ℝ)^(0.45:ℝ) < ‖intervalEndpoint cfg s j w.1-σ • w.2 j‖}
  have mBad : MeasurableSet bad := by
    have eq : bad = ⋃ j : ℕ, ⋃ (_ : j ≤ n), {w | (n:ℝ)^(0.45:ℝ) < ‖intervalEndpoint cfg s j w.1-σ • w.2 j‖} := by ext; simp [bad]
    rw [eq]
    refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const ?_
    have endpt : Measurable (intervalEndpoint cfg s j) := (measurable_pi_apply j).comp (measurable_intervalPath hc s)
    exact ((endpt.comp measurable_fst).sub (((measurable_trajectory_eval (d:=d) j).comp measurable_snd).const_smul σ)).norm
  change M.map π bad ≤ _
  rw [Measure.map_apply mπ mBad]
  apply (measure_mono ?_).trans compare
  rintro w ⟨j,hj,large⟩
  have eq : σ • F w j = (Real.sqrt d)⁻¹ • w.2 ((V.toNNReal/b)*j) := by
    dsimp only [F,ContinuousMap.coe_mk]
    rw [βsq,smul_smul,sig]
    congr 1
    field_simp [show (β:ℝ) ≠ 0 from ne_of_gt βp]
  change (n:ℝ)^(0.45:ℝ) < ‖intervalEndpoint cfg s j w.1-σ • F w j‖ at large
  rw [eq] at large
  exact ⟨j,hj,space.trans_lt large⟩

end Capacity.Paper62
