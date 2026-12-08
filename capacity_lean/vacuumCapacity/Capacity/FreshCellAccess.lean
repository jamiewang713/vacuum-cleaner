import Capacity.TranslatedAnnularEntrance
import Capacity.GoodCellSuccessTransfer

/-! Fresh good-cell access from Lemma 5 and the authorized deterministic-split
concatenation. The source is independent of the entrance prefix. The failure
probability is subtracted unconditionally. All three success conclusions are
included, in particular local-return exclusion throughout the full horizon. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Parameters

theorem measurableSet_goodCellAccessEvent {d : ℕ} (p : Parameters d)
    {A : Set (Space d)} (hA : MeasurableSet A) :
    MeasurableSet (p.goodCellAccessEvent A) := by
  unfold goodCellAccessEvent
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter (fun n : ℕ ↦ MeasurableSet.iInter (fun _ : 1 ≤ n ↦
    MeasurableSet.iInter (fun _ : n ≤ ⌊2 * p.R ^ 2⌋₊ ↦
      hA.compl.preimage (measurable_pi_apply n))))).inter
      (measurableSet_countingSuccess measurableSet_ball measurableSet_ball _ _ _ _)

theorem goodCellAccessEvent_congr_prefix {d : ℕ} (p : Parameters d)
    (A : Set (Space d)) {v w : Path d}
    (h : ∀ k ≤ ⌊2 * p.R ^ 2⌋₊, v k = w k) :
    v ∈ p.goodCellAccessEvent A ↔ w ∈ p.goodCellAccessEvent A := by
  apply and_congr
  · exact forall_congr' (fun k ↦ forall_congr' (fun _ ↦
      forall_congr' (fun hk ↦ by rw [h k hk])))
  · exact countingSuccess_congr_prefix _ _ _ _ _ _ (by simpa using h)

theorem cell_dist_gridCenter_sharp {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    {k : GridIndex d} {z : Space d} (hz : z ∈ p.cell k) :
    dist z (p.gridCenter k) ≤ p.L / (200 * (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from by have := hp.1; omega)
  have hs : (d : ℝ) ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
    rw [Real.sqrt_eq_rpow]
    conv_rhs => lhs; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd0]
    norm_num
  have hr := dist_le_sqrt_dim_mul_of_coordinates
    (div_nonneg (p.delta_pos_of_admissible hp).le (by norm_num)) hz
  have he : Real.sqrt d * (p.delta / 2) = p.L / (200 * (d : ℝ)) := by
    unfold delta
    rw [hs]
    field_simp
    ring
  rwa [he] at hr

theorem entranceTime_le_global_horizon {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    annularEntranceTime d p.L ≤ ⌊2 * p.R ^ 2⌋₊ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from by have := hp.1; omega)
  have hR0 : 0 ≤ p.R := by unfold R; positivity
  have hr0 : 0 ≤ p.r := (by norm_num : (0 : ℝ) ≤ 1).trans (p.admissible_scale_bounds hp).1
  have hrR : p.r ≤ p.R := hp.2.2.2.1.trans (div_le_self hR0 hd1)
  have hs := pow_le_pow_left₀ hr0 hrR 2
  apply Nat.le_floor
  have he := p.entranceTime_le_local_time hp
  nlinarith [sq_nonneg p.R]

set_option maxHeartbeats 800000 in
/-- The exact fresh estimate before choosing a cutoff. The annular premise is
discharged by Lemma 5 in the final large-dimension theorem. It is not a model
assumption. The history is any measurable set having the stated shell geometry. -/
theorem fresh_goodCellAccess_lower
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (p : Parameters d)
    (hProcess : UnitPoissonCountLaw μ config) (hp : p.AdmissibleScales)
    (ha : p.a ≤ p.L / (5 * (d : ℝ)))
    (hentrance : AnnularEntranceAtScale (poissonGreedyLaw μ config) 2 p.L)
    {Cc cc q : ℝ} (hCc : 0 ≤ Cc) (hcc : 0 ≤ cc) (hq : 0 < q)
    (hconcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config)
      ⌊3 * p.R ^ 2⌋₊ p.xi Cc cc)
    {A : Set (Space d)} (hA : MeasurableSet A) {k : GridIndex d} {w : Space d}
    (hk : p.preEscapable (poissonGreedyLaw μ config) A (ENNReal.ofReal q) k)
    (hw : w ∈ ball (p.gridCenter k) p.L) (hwA : w ∈ A)
    (hshell : A ⊆ (ball (p.gridCenter k) (p.L - 2 * Real.sqrt d))ᶜ) :
    ENNReal.ofReal (q / 2 * p.L ^ (-(101 / 100 : ℝ)) -
      Cc * Real.exp (-(cc / 4) * (Real.log p.L) ^ 2)) ≤
        poissonGreedyLaw μ config w (p.goodCellAccessEvent A) := by
  let law := poissonGreedyLaw μ config
  let : IsProbabilityMeasure (law w) := hProcess.greedyLaw_isProbabilityMeasure w
  let : IsProbabilityMeasure (law 0) := hProcess.greedyLaw_isProbabilityMeasure 0
  let N := annularEntranceTime d p.L
  let H := ⌊2 * p.R ^ 2⌋₊
  have hN1 : 1 ≤ N := (annularEntranceTime_bounds (by have := hp.1; omega)
    (p.exp_half_dim_le_L hp)).1
  have hNH : N ≤ H := p.entranceTime_le_global_horizon hp
  have hH3 : N + (H - N) ≤ ⌊3 * p.R ^ 2⌋₊ := by
    rw [Nat.add_sub_of_le hNH]
    exact Nat.floor_mono (by nlinarith [sq_nonneg p.R])
  have hqhalf : ENNReal.ofReal (q / 2) < p.escapeWeight law A k :=
    (ENNReal.ofReal_lt_ofReal_iff hq).mpr (by linarith) |>.trans_le hk.2.2
  obtain ⟨z, hz⟩ := lt_iSup_iff.mp hqhalf
  obtain ⟨hzcell, hzprob⟩ := lt_iSup_iff.mp hz
  have hS := measurableSet_translatedEntrance p.L (p.gridCenter k) w hA
  have hEsc : MeasurableSet (p.escapeEvent (p.obstacle A)) :=
    p.measurableSet_escapeEvent isClosed_cthickening.measurableSet
  let S := translatedEntrance p.L (p.gridCenter k) w A
  let E : Set (Path d × Path d) :=
    {uv | (fun j ↦ z + uv.2 j) ∈ p.escapeEvent (p.obstacle A)}
  have hE : MeasurableSet E := hEsc.preimage (by fun_prop)
  have hsource : ENNReal.ofReal (q / 2) ≤ law 0 {v | (fun j ↦ z + v j) ∈
      p.escapeEvent (p.obstacle A)} := by
    have hzlaw : law z = (law 0).map (fun v : Path d ↦ fun j ↦ z + v j) :=
      congrFun hProcess.poissonGreedyLaw_eq_translatedFreshLaw z
    rw [hzlaw, Measure.map_apply (by fun_prop) hEsc] at hzprob
    exact hzprob.le
  obtain ⟨γ, hγ, herror⟩ := hconcat w N (H - N) hN1 hH3
  rw [Nat.add_sub_of_le hNH] at herror
  let : IsProbabilityMeasure γ := hγ.probability
  have hprod := hγ.fresh_step_lower hS hE
    (translatedEntrance_frozen p.L (p.gridCenter k) w A)
    (fun _ _ ↦ Iff.rfl) (ENNReal.ofReal (q / 2)) (fun _ _ ↦ hsource)
  have henter := hProcess.translated_annular_entrance hentrance (p.gridCenter k) w hA
    hw hshell hwA hk.2.1
  let Bad : Set (Path d × Path d) :=
    prefixDiscrepancy N H (fun j ↦ ((N : ℝ) + j) ^ (3 * p.xi))
  let Success : Set (Path d × Path d) := {uv | uv.1 ∈ p.goodCellAccessEvent A}
  have hsub : {uv | uv.1 ∈ S ∧ uv ∈ E} ⊆ Success ∪ Bad := by
    intro uv huv
    by_cases hb : uv ∈ Bad
    · exact Or.inr hb
    apply Or.inl
    apply p.goodCellAccessEvent_of_coupled_escape hp ha uv.1 (fun j ↦ z + uv.2 j)
      (huv.1.1.symm ▸ hwA) (huv.1.1.symm ▸
        p.local_cell_discovery_mem_countingLocalBall hp hk.1 hw) huv.2 N
      (p.entranceTime_le_local_time hp) (fun j hj hjN ↦ (huv.1.2.1 j hj hjN).2)
    intro s hs hsH
    have htime : N + s ≤ H := Nat.le_floor hsH
    have hclose : dist (uv.1 (N + s)) (uv.1 N + uv.2 s) ≤
        (2 * (N : ℝ) + s) ^ (3 * p.xi) := by
      have he : ((N : ℝ) + (N + s : ℕ)) ^ (3 * p.xi) ≥
          dist (uv.1 (N + s)) (prefixJoin N uv (N + s)) :=
        le_of_not_gt (fun he ↦ hb ⟨N + s, htime, he⟩)
      rw [prefixJoin_eq_suffix N uv hs] at he
      simpa only [Nat.cast_add, show (N : ℝ) + (N + s) = 2 * N + s by ring] using he
    have hzdist := p.cell_dist_gridCenter_sharp hp hzcell
    have hu : dist (uv.1 N) (p.gridCenter k) < (1 - 1 / (d : ℝ)) * p.L := huv.1.2.2
    have hmargin : dist (uv.1 N) z ≤ p.L - 199 * p.L / (200 * (d : ℝ)) := by
      have ht := dist_triangle (uv.1 N) (p.gridCenter k) z
      rw [dist_comm (p.gridCenter k) z] at ht
      have heq : (1 - 1 / (d : ℝ)) * p.L + p.L / (200 * (d : ℝ)) =
          p.L - 199 * p.L / (200 * (d : ℝ)) := by ring
      linarith
    have ht := dist_triangle (uv.1 (N + s)) (uv.1 N + uv.2 s) (z + uv.2 s)
    rw [dist_add_right] at ht
    linarith
  have hsuccess : γ Success = law w (p.goodCellAccessEvent A) := by
    dsimp only [law]
    rw [← hγ.actual_law, Measure.map_apply measurable_fst (p.measurableSet_goodCellAccessEvent hA)]
    rfl
  have hmain : ENNReal.ofReal (q / 2 * p.L ^ (-(101 / 100 : ℝ))) ≤
      law w (p.goodCellAccessEvent A) +
        ENNReal.ofReal (Cc * Real.exp (-(cc / 4) * (Real.log p.L) ^ 2)) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ q / 2)]
    have hmul : ENNReal.ofReal (q / 2) * ENNReal.ofReal (p.L ^ (-(101 / 100 : ℝ))) ≤
        ENNReal.ofReal (q / 2) * law w (translatedEntrance p.L (p.gridCenter k) w A) := by
      gcongr
    apply hmul.trans (hprod.trans ?_)
    apply (measure_mono hsub).trans ((measure_union_le Success Bad).trans ?_)
    rw [hsuccess]
    apply add_le_add le_rfl
    exact herror.trans (ENNReal.ofReal_le_ofReal
      (annularEntranceTime_error_le (by have := hp.1; omega) (p.exp_half_dim_le_L hp) hCc hcc))
  apply ENNReal.ofReal_le_of_le_toReal
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hmain
  have hL0 : 0 ≤ p.L := (by norm_num : (0 : ℝ) ≤ 1).trans (p.admissible_scale_bounds hp).2.1
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ q / 2 * p.L ^ (-(101 / 100 : ℝ))),
    ENNReal.toReal_ofReal (mul_nonneg hCc (Real.exp_pos _).le)] at ht
  linarith

end Capacity.Parameters
