import Paper62.CutoffReturnInduction

/-! Empty Poisson queries up to the dyadic base horizon in Section 2. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Exact reset probability for a fixed tip and a fixed measurable active history. -/
theorem cutoff_void_probability {μ : Measure Ω} {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (a : ℝ) (x : Space d) {F : Set (Space d)}
    (hF : MeasurableSet F) :
    μ {ω | ¬(cutoffCandidates a x F (config ω)).1.Nonempty} =
      ENNReal.ofReal (Real.exp (-volume.real (closedBall x (1.05*a) \ F))) := by
  let E : PoissonWindow d := ⟨closedBall x (1.05*a) \ F, measurableSet_closedBall.diff hF,
    isBounded_closedBall.subset sdiff_subset⟩
  have he : {ω | ¬(cutoffCandidates a x F (config ω)).1.Nonempty} =
      {ω | Disjoint (translateConfiguration x (config ω)).1 E.1} := by
    ext ω
    constructor
    · intro h
      apply Set.disjoint_left.mpr
      rintro _ ⟨z,hz,rfl⟩ ⟨hr,hout⟩
      exact h ⟨z,hz,by simpa [mem_closedBall, dist_eq_norm] using hr,hout⟩
    · rintro h ⟨z,hz,hr,hout⟩
      apply Set.disjoint_left.mp h ⟨z,hz,rfl⟩
      exact ⟨by simpa [mem_closedBall, dist_eq_norm] using hr,hout⟩
  rw [he]
  exact (hp.translate x).void_probability E

/-- A sparse observed prefix exposes at least half the query volume. This
applies after every possible sequence of earlier resets. -/
theorem cutoff_sparse_void_le {μ : Measure Ω} {config : Ω → Configuration d}
    (hd : 0 < d) (hp : UnitPoissonCountLaw μ config) {H : ℝ}
    (hc : H*(2.1 : ℝ)^4*(1.05*Real.sqrt 3/2)^d ≤ 1.05^d/2)
    (x : Space d) (q : ℕ → Configuration d) (θ : ℕ → sphere (0 : Space d) 1) (j : ℕ) :
    let a := unitVolumeRadius d
    let Y := cutoffRun a (x,∅) q θ
    sparsePositions a H (fun i => (Y i).1) j →
    μ {ω | ¬(cutoffCandidates a (Y j).1 (Y j).2 (config ω)).1.Nonempty} ≤
      ENNReal.ofReal (Real.exp (-(1.05 : ℝ)^d/2)) := by
  intro a Y hs
  obtain ⟨W,k,hist,hsp,hjump,hext⟩ := cutoffRun_active_geometry
    (unitVolumeRadius_pos d).le x q θ j hs
  change (Y j).2 = openSearchHistory W k at hist
  let F := openSearchHistory W k
  let z := (Y j).1
  have hF : MeasurableSet F :=
    (measurableSet_openSearchHistory k).preimage (measurable_const.prodMk measurable_id)
  have hv := (sparse_ball_overlap_le hd W le_rfl hsp hjump z hext).trans
    (ENNReal.ofReal_le_ofReal hc)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hb : volume (ball z (1.05*a)) = ENNReal.ofReal ((1.05 : ℝ)^d) := by
    rw [Measure.addHaar_ball_mul_of_pos volume z (by norm_num : (0 : ℝ) < 1.05),
      finrank_euclideanSpace_fin, volume_ball_unitVolumeRadius hd, mul_one]
  have hadd := measureReal_sdiff_add_inter (μ := volume) (s := ball z (1.05*a)) hF
    (by rw [hb]; exact ENNReal.ofReal_ne_top)
  have hb' : volume.real (ball z (1.05*a)) = (1.05 : ℝ)^d := by
    rw [measureReal_def, hb, ENNReal.toReal_ofReal (by positivity)]
  rw [hb'] at hadd
  have hle := measureReal_mono (μ := volume)
    (sdiff_subset_sdiff_left (ball_subset_closedBall (x := z) (ε := 1.05*a)) (t := F))
    ((isBounded_closedBall.subset sdiff_subset).measure_lt_top.ne)
  rw [hist, cutoff_void_probability hp a z hF]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  change volume.real (ball z (1.05*a) ∩ F) ≤ (1.05 : ℝ)^d/2 at hreal
  linarith

local notation "Stream" => ℕ → Ω × sphere (0 : Space d) 1

/-- Probability of any empty query made with a sparse observed prefix,
uniformly through a deterministic horizon. -/
theorem cutoff_sparse_void_through {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hd : 0 < d) (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) {H : ℝ}
    (hsmall : H*(2.1 : ℝ)^4*(1.05*Real.sqrt 3/2)^d ≤ 1.05^d/2) (N : ℕ) :
    let a := unitVolumeRadius d
    let Y := sampledCutoffRun a config (0,∅)
    cutoffInnovationLaw hd μ {w | ∃ j < N, sparsePositions a H (fun i => (Y w i).1) j ∧
      ¬(cutoffCandidates a (Y w j).1 (Y w j).2 (config (w j).1)).1.Nonempty} ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(1.05 : ℝ)^d/2)) := by
  intro a Y
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  let S (j : ℕ) (w : Stream) := sparsePositions a H (fun i => (Y w i).1) j
  have htail (w : Stream) : noiseTail 0 w = w := by funext i; simp [noiseTail]
  have hS (j : ℕ) (w : Stream) : cutoffBlockSparse a H config 0 j w ↔ S j w := by
    simp [cutoffBlockSparse, htail, S, Y]
  let E (j : ℕ) := {p : Stream × (Ω × sphere (0 : Space d) 1) | S j p.1 ∧
    ¬(cutoffCandidates a (Y p.1 j).1 (Y p.1 j).2 (config p.2.1)).1.Nonempty}
  have hE (j : ℕ) : MeasurableSet (E j) := by
    have hsp : MeasurableSet {w : Stream | S j w} := by
      simpa only [hS] using cutoffBlockSparse_measurable a H hc 0 j
    have hq (k : ℕ) : Measurable (fun p : Stream × (Ω × sphere (0 : Space d) 1) =>
        config (p.1 k).1) := hc.comp (measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst))
    have he (k : ℕ) : Measurable (fun p : Stream × (Ω × sphere (0 : Space d) 1) =>
        (p.1 k).2) := measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst)
    have hY := cutoffRun_measurable a 0 MeasurableSet.empty hq he j
    have hcfg : Measurable (fun p : Stream × (Ω × sphere (0 : Space d) 1) => config p.2.1) :=
      hc.comp (measurable_fst.comp measurable_snd)
    have hK : Measurable (fun p : Stream × (Ω × sphere (0 : Space d) 1) =>
        cutoffCandidates a (Y p.1 j).1 (Y p.1 j).2 (config p.2.1)) :=
      measurable_moving_restrictConfiguration hcfg
        ((measurableSet_le measurable_snd.norm measurable_const).inter
          (hY.2.compl.preimage (measurable_fst.prodMk ((hY.1.comp measurable_fst).add measurable_snd))))
    apply (hsp.preimage measurable_fst).inter
    apply MeasurableSet.compl
    change MeasurableSet {p : Stream × (Ω × sphere (0 : Space d) 1) |
      (cutoffCandidates a (Y p.1 j).1 (Y p.1 j).2 (config p.2.1)).1.Nonempty}
    simpa [Set.Nonempty] using (measurableSet_exists_configuration hK (P := fun _ _ => True) (by simp))
  have hprob (j : ℕ) : cutoffInnovationLaw hd μ {w | (w,w j) ∈ E j} ≤
      ENNReal.ofReal (Real.exp (-(1.05 : ℝ)^d/2)) := by
    apply next_noise_test_le ν j (hE j)
    · intro w v h y
      have he : Y w j = Y v j := cutoffRun_congr a _
        (fun i hi => congrArg (fun z : Ω × sphere (0 : Space d) 1 => config z.1) (h i hi))
        (fun i hi => congrArg Prod.snd (h i hi))
      have hs := cutoffBlockSparse_congr a H config (Nat.zero_le j) h
      simp only [hS] at hs
      simp only [E, mem_ofPred_eq, hs, he]
    · intro w
      by_cases hs : S j w
      · rw [show ν {y | (w,y) ∈ E j} = μ {ω |
            ¬(cutoffCandidates a (Y w j).1 (Y w j).2 (config ω)).1.Nonempty} by
          change (μ.prod (uniformDirection d)) ((fun y => (w,y)) ⁻¹' E j) = _
          rw [Measure.prod_apply_symm ((hE j).preimage measurable_prodMk_left)]
          simp [E, hs, preimage]]
        exact cutoff_sparse_void_le hd hp hsmall 0 _ _ j hs
      · simp [E, hs]
  have hsub : {w | ∃ j < N, S j w ∧
      ¬(cutoffCandidates a (Y w j).1 (Y w j).2 (config (w j).1)).1.Nonempty} ⊆
      ⋃ j ∈ Finset.range N, {w | (w,w j) ∈ E j} := by
    rintro w ⟨j,hj,h⟩
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,h⟩
  apply ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.range N) => hprob j)

private theorem eventually_query_overlap_half {h₁ : ℝ} (hh : h₁ ≤ Real.log 1.05) :
    ∀ᶠ d : ℕ in atTop, Real.exp (h₁*d)*(2.1 : ℝ)^4*(1.05*Real.sqrt 3/2)^d ≤ 1.05^d/2 := by
  have he : Real.exp h₁ ≤ 1.05 := (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (by norm_num))
  have hroot : Real.sqrt 3 ≤ 1.8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hb : Real.exp h₁ * (Real.sqrt 3/2) ≤ 0.95 := by
    calc
      _ ≤ (1.05 : ℝ)*(1.8/2) := by gcongr
      _ ≤ _ := by norm_num
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 0.95)
    (by norm_num : (0.95 : ℝ) < 1)).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1/(2*2.1^4))
  filter_upwards [ht] with d hd
  have hp := (pow_le_pow_left₀ (by positivity) hb d).trans hd.le
  have hm := mul_le_mul_of_nonneg_right hp (show 0 ≤ (1.05 : ℝ)^d by positivity)
  rw [mul_pow] at hm
  rw [mul_comm h₁, Real.exp_nat_mul, show (1.05 : ℝ)*Real.sqrt 3/2 =
    (Real.sqrt 3/2)*1.05 by ring, mul_pow]
  linarith only [hm]

private theorem eventually_void_base_error {α : ℝ} (hα : 0 < α) (ha : 8*α < Real.log 1.05) :
    ∀ᶠ d : ℕ in atTop, let N : ℝ := baseHorizon α d
      Real.exp (-2*Real.log (4*N)^8) + N*Real.exp (-(1.05 : ℝ)^d/2) ≤
        Real.exp (-Real.log (4*N)^8) := by
  have hb : Real.exp (8*α)/1.05 < 1 := (div_lt_one (by norm_num)).mpr
    ((Real.exp_lt_exp.mpr ha).trans_eq (Real.exp_log (by norm_num)))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1/(6*8^8))
  filter_upwards [ht] with d hd
  intro N
  let q := Real.exp (α*d)
  have hq : 1 ≤ q := Real.one_le_exp (by positivity)
  have hN := baseHorizon_spec α d
  have hN₁ : 1 ≤ N := ((Real.one_le_exp (Real.exp_pos _).le).trans hN.1.1.2.le)
  have hN₀ : 0 < N := by linarith
  have hlog₁ : 1 ≤ Real.log (4*N) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith only [Real.exp_one_lt_three,hN₁])
  have hl := Real.log_le_log (by positivity : 0 < 4*N)
    (show 4*N ≤ 8*Real.exp q by linarith only [hN.2])
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hl
  have hL : Real.log (4*N) ≤ 8*q := by
    linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8),hq]
  have hL8 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (4*N)) hL 8
  have hlogN := (Real.log_le_log hN₀ (show N ≤ 4*N by linarith)).trans
    (show Real.log (4*N) ≤ Real.log (4*N)^8 by
      simpa only [pow_one] using pow_le_pow_right₀ hlog₁ (by decide : 1 ≤ 8))
  have he : Real.exp (8*α)^d = q^8 := by
    dsimp [q]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [div_pow, he] at hd
  have hm := (div_lt_iff₀ (by positivity)).mp hd
  rw [mul_pow] at hL8
  have hcost : Real.log N - (1.05 : ℝ)^d/2 ≤ -2*Real.log (4*N)^8 := by
    linarith only [hL8, hlogN, hm]
  have htail : N*Real.exp (-(1.05 : ℝ)^d/2) ≤ Real.exp (-2*Real.log (4*N)^8) := by
    nth_rw 1 [← Real.exp_log hN₀]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hcost])
  have h₁ : 2 ≤ Real.exp (Real.log (4*N)^8) := by
    linarith only [Real.add_one_le_exp (Real.log (4*N)^8), one_le_pow₀ hlog₁ (n := 8)]
  have hdouble := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-2*Real.log (4*N)^8)).le
  rw [← Real.exp_add, show Real.log (4*N)^8 + -2*Real.log (4*N)^8 =
    -Real.log (4*N)^8 by ring] at hdouble
  linarith only [htail,hdouble]

/-- At the paper's base horizon, the cutoff run is sparse and uses only
successful Poisson queries except on an event of probability at most Δ. -/
theorem cutoff_reset_or_nonsparse_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      let N := baseHorizon α d
      let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config (0,∅)
      cutoffInnovationLaw hd μ {w | ¬ sparsePositions a (Real.exp (h₁*d)) (fun i => (Y w i).1) N ∨
        ∃ j < N, ¬(cutoffCandidates a (Y w j).1 (Y w j).2 (config (w j).1)).1.Nonempty} ≤
        ENNReal.ofReal (Real.exp (-Real.log (4*N)^8)) := by
  obtain ⟨h₀,hpos,hocc⟩ := cutoff_sparse_through_base.{u}
  refine ⟨min h₀ (Real.log 1.05), lt_min hpos (Real.log_pos (by norm_num)), ?_⟩
  intro h₁ hp₁ hh α hα hhα
  have hlog := hh.trans (min_le_right ..)
  filter_upwards [hocc h₁ hp₁ (hh.trans (min_le_left ..)) α hα hhα,
    eventually_query_overlap_half hlog, eventually_void_base_error hα (by linarith only [hlog,hhα,hα])]
    with d hs hsmall herror
  intro hd Ω _ μ _ config hp hc N a Y
  let S (w : ℕ → Ω × sphere (0 : Space d) 1) (j : ℕ) :=
    sparsePositions a (Real.exp (h₁*d)) (fun i => (Y w i).1) j
  let V (w : ℕ → Ω × sphere (0 : Space d) 1) (j : ℕ) :=
    ¬(cutoffCandidates a (Y w j).1 (Y w j).2 (config (w j).1)).1.Nonempty
  have hsub : {w | ¬S w N ∨ ∃ j < N, V w j} ⊆
      {w | ¬S w N} ∪ {w | ∃ j < N, S w j ∧ V w j} := by
    rintro w (h | ⟨j,hj,hv⟩)
    · exact Or.inl h
    · by_cases hs : S w N
      · exact Or.inr ⟨j,hj,sparsePositions_mono hs hj.le,hv⟩
      · exact Or.inl hs
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  apply (add_le_add (hs hd hp hc) (cutoff_sparse_void_through hd hp hc hsmall N)).trans
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  exact ENNReal.ofReal_le_ofReal herror

end Capacity.Paper62
