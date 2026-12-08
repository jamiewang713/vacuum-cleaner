import Paper62.CutoffVoid
import Paper62.CutoffTransfer

/-! Capped jumps, occupation and returns for the original Poisson greedy walk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- A single exceptional event controls sparsity of the cutoff walk and
agreement of every ordinary position with its cutoff counterpart. -/
theorem ordinary_cutoff_agreement_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      let N := baseHorizon α d
      let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config (0,∅)
      let W (w : ℕ → Ω × sphere (0 : Space d) 1) := intervalPath config 0 (fun j => (w j).1)
      cutoffInnovationLaw hd μ {w | ¬sparsePositions a (Real.exp (h₁*d)) (fun j => (Y w j).1) N ∨
        ∃ j ≤ N, W w j ≠ (Y w j).1} ≤ ENNReal.ofReal (Real.exp (-Real.log (4*N)^8)) := by
  obtain ⟨h₀,hpos,hvoid⟩ := cutoff_reset_or_nonsparse_through_base.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ hp₁ hh α hα hhα
  filter_upwards [hvoid h₁ hp₁ hh α hα hhα] with d hfail
  intro hd Ω _ μ _ config hp hc N a Y W
  apply le_trans (measure_mono_ae ?_) (hfail hd hp hc)
  filter_upwards [ordinary_eq_cutoff_until_reset hd hp hc a] with w hw
  rintro (hs | ⟨j,hj,hne⟩)
  · exact Or.inl hs
  · right
    by_contra! h
    exact hne (hw j (fun k hk => h k (hk.trans_le hj)))

theorem sparsePositions_of_prefix {d : ℕ} {a H : ℝ} {W V : Path d} {N : ℕ}
    (he : ∀ j ≤ N, W j = V j) (hs : sparsePositions a H V N) : sparsePositions a H W N := by
  intro x u hu
  have hfilter : (Finset.range (N+1)).filter (fun i => dist (W i) x < u*a) =
      (Finset.range (N+1)).filter (fun i => dist (V i) x < u*a) := by
    apply Finset.filter_congr
    intro i hi
    rw [he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  simpa only [hfilter] using (show
    (((Finset.range (N+1)).filter (fun i => dist (V i) x < u*a)).card : ℝ) ≤ H*u^4 from hs x u hu)

/-- Proposition 2.1(1) for the original Poisson count law. All jumps and
all occupation tests share the single stated exceptional probability. -/
theorem ordinary_sparse_jumps_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config →
      let N := baseHorizon α d
      let a := unitVolumeRadius d
      poissonGreedyLaw μ config 0 {v | ¬sparsePositions a (Real.exp (h₁*d)) v N ∨
        ∃ j < N, 1.05*a < dist (v j) (v (j+1))} ≤
        ENNReal.ofReal (Real.exp (-Real.log (4*N)^8)) := by
  obtain ⟨h₀,hpos,hagr⟩ := ordinary_cutoff_agreement_through_base.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ hp₁ hh α hα hhα
  filter_upwards [hagr h₁ hp₁ hh α hα hhα, eventually_ge_atTop 1] with d hagr hd
  intro Ω _ μ config hp N a
  let := hp.completion.isProbabilityMeasure
  let cfg : NullMeasurableSpace Ω μ → Configuration d := config
  have hc : Measurable cfg := hp.configuration_measurable_completion
  let W (w : ℕ → NullMeasurableSpace Ω μ × sphere (0 : Space d) 1) := intervalPath cfg 0 (fun j => (w j).1)
  let Y := sampledCutoffRun a cfg (0,∅)
  have hW : Measurable W := (measurable_intervalPath hc 0).comp
    (measurable_pi_lambda _ (fun j => measurable_fst.comp (measurable_pi_apply j)))
  have hB : MeasurableSet {v : Path d | ¬sparsePositions a (Real.exp (h₁*d)) v N ∨
        ∃ j < N, 1.05*a < dist (v j) (v (j+1))} := by
    apply (isClosed_sparsePositions a _ N).measurableSet.compl.union
    change MeasurableSet {v : Path d | ∃ j < N, 1.05*a < dist (v j) (v (j+1))}
    simp only [Set.ofPred_exists,Set.ofPred_and]
    exact MeasurableSet.iUnion (fun i => (by simp : MeasurableSet {v : Path d | i < N}).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply (i+1)))))
  have hlaw := ordinary_cutoff_stream_law hd hp.completion hc 0
  rw [hp.poissonGreedyLaw_completion] at hlaw
  rw [← hlaw,Measure.map_apply hW hB]
  apply le_trans (measure_mono ?_) (hagr hd hp.completion hc)
  intro w hw
  change ¬sparsePositions a (Real.exp (h₁*d)) (fun j => (Y w j).1) N ∨
    ∃ j ≤ N, W w j ≠ (Y w j).1
  by_contra! h
  have he (j : ℕ) (hj : j ≤ N) : W w j = (Y w j).1 := h.2 j hj
  rcases hw with hs | ⟨j,hj,hjump⟩
  · exact hs (sparsePositions_of_prefix he h.1)
  · change 1.05*a < dist (W w j) (W w (j+1)) at hjump
    rw [he j hj.le,he (j+1) hj,dist_comm] at hjump
    exact hjump.not_ge (cutoffStep_invariants (unitVolumeRadius_pos d).le (Y w j)
      (cfg (w j).1) (w j).2).1

private theorem ordinary_return_scales {d n N : ℕ} (hd : 100 ≤ d) (hn : d^100 ≤ n)
    (hnN : n ≤ N) (hH : (d : ℝ) ≤ Real.log (4*N)) :
    2*(n : ℝ)^(-(d : ℝ)/5) + Real.exp (-Real.log (4*N)^8) ≤ (n : ℝ)^(-(d : ℝ)/8) := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₁ : 1 ≤ d := by omega
  have hdn : d ≤ n := (show d ≤ d^100 by
    simpa only [pow_one] using pow_le_pow_right₀ hd₁ (by decide : 1 ≤ 100)).trans hn
  have hn₃ : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := by linarith
  have hln : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn₀).mpr (by linarith only [Real.exp_one_lt_three, hn₃])
  have hnN' : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
  have hL := Real.log_le_log hn₀ (show (n : ℝ) ≤ 4*N by linarith only [hnN', hn₀])
  have hprod := mul_le_mul hL hH (Nat.cast_nonneg d) (by linarith : 0 ≤ Real.log (4*N))
  have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ Real.log (4*N)) (by decide : 2 ≤ 8)
  have hpos := mul_nonneg (by linarith : 0 ≤ Real.log n) (Nat.cast_nonneg d)
  rw [Real.rpow_def_of_pos hn₀, Real.rpow_def_of_pos hn₀]
  have htail : Real.exp (-Real.log (4*N)^8) ≤ Real.exp (Real.log n * (-(d : ℝ)/5)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hprod,hpow,hpos])
  have hm := mul_le_mul hln hd' (by norm_num : (0 : ℝ) ≤ 100) (by linarith : 0 ≤ Real.log n)
  have hthree : 3 ≤ Real.exp (Real.log n * (3*d/40)) := by
    linarith only [hm, Real.add_one_le_exp (Real.log n * (3*d/40))]
  have h := mul_le_mul_of_nonneg_right hthree (Real.exp_pos (Real.log n * (-(d : ℝ)/5))).le
  rw [← Real.exp_add, show Real.log n * (3*d/40) + Real.log n * (-(d : ℝ)/5) =
    Real.log n * (-(d : ℝ)/8) by ring] at h
  linarith only [h,htail]

/-- The return clause of Proposition 2.1(2) for the original walk. The
same bound holds on a closed ball about any deterministic center. -/
theorem ordinary_return_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config → ∀ n : ℕ, d^100 ≤ n → n ≤ baseHorizon α d → ∀ x : Space d,
      poissonGreedyLaw μ config 0 {v | v n ∈ closedBall x (unitVolumeRadius d*(n : ℝ)^(1/4 : ℝ))} ≤
        ENNReal.ofReal ((n : ℝ)^(-(d : ℝ)/8)) := by
  obtain ⟨ha,hpa,hagr⟩ := ordinary_cutoff_agreement_through_base.{u}
  obtain ⟨hr,hpr,hret⟩ := cutoff_return_through_base.{u}
  refine ⟨min ha hr, lt_min hpa hpr,?_⟩
  intro h₁ hp₁ hh α hα hhα
  filter_upwards [hagr h₁ hp₁ (hh.trans (min_le_left ..)) α hα hhα,
    hret h₁ hp₁ (hh.trans (min_le_right ..)) α hα hhα, eventually_ge_atTop 100,
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 (Real.one_lt_exp_iff.mpr hα)).bound
      (by norm_num : (0 : ℝ) < 1)] with d hagr hret hdim hexp
  intro Ω _ μ config hp n hn hnN x
  have hd : 0 < d := by omega
  let N := baseHorizon α d
  let a := unitVolumeRadius d
  let := hp.completion.isProbabilityMeasure
  let cfg : NullMeasurableSpace Ω μ → Configuration d := config
  have hc : Measurable cfg := hp.configuration_measurable_completion
  let W (w : ℕ → NullMeasurableSpace Ω μ × sphere (0 : Space d) 1) := intervalPath cfg 0 (fun j => (w j).1)
  let Y := sampledCutoffRun a cfg (0,∅)
  have hW : Measurable W := (measurable_intervalPath hc 0).comp
    (measurable_pi_lambda _ (fun j => measurable_fst.comp (measurable_pi_apply j)))
  have hlaw := ordinary_cutoff_stream_law hd hp.completion hc 0
  rw [hp.poissonGreedyLaw_completion] at hlaw
  let B := closedBall x (a*(n : ℝ)^(1/4 : ℝ))
  have hB : MeasurableSet {v : Path d | v n ∈ B} := measurableSet_closedBall.preimage (measurable_pi_apply n)
  rw [← hlaw,Measure.map_apply hW hB]
  have hsub : {w | W w n ∈ B} ⊆ {w | (Y w n).1 ∈ B} ∪
      {w | ¬sparsePositions a (Real.exp (h₁*d)) (fun j => (Y w j).1) N ∨
        ∃ j ≤ N, W w j ≠ (Y w j).1} := by
    intro w hw
    by_cases he : W w n = (Y w n).1
    · exact Or.inl (show (Y w n).1 ∈ B from he ▸ (show W w n ∈ B from hw))
    · exact Or.inr (Or.inr ⟨n,hnN,he⟩)
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  apply (add_le_add (hret hd hp.completion hc n hn hnN x) (hagr hd hp.completion hc)).trans
  rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal (ordinary_return_scales hdim hn hnN ?_)
  have hlarge : (d : ℝ) ≤ Real.exp (α*d) := by
    rw [mul_comm, Real.exp_nat_mul]
    simpa [Real.norm_of_nonneg, (Real.exp_pos α).le] using hexp
  apply hlarge.trans
  have hN := (baseHorizon_spec α d).1.1.2
  have hN₀ : 0 < (N : ℝ) := (Real.exp_pos _).trans hN
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  change Real.exp (Real.exp (α*d)) ≤ 4*N
  linarith only [hN,hN₀]

end Capacity.Paper62
