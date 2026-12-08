import Paper62.CutoffIsotropy
import Paper62.CutoffFirstDifference
import Paper62.SparseReturn

/-! Lemma 2.2: agreement starting from a realizable sparse cutoff history.
The shorter-time return induction hypothesis is imposed on the fresh cutoff
walk built from the same Poisson proposal law and independent directions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

private theorem cutoff_late_visit {d j : ℕ} (hd : 32 ≤ d) (hj : 65536 ≤ j)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {s : Space d × Set (Space d)} {H : ℝ} (hs : SparseCutoffState (unitVolumeRadius d) H s)
    (hH : H ≤ (1.01 : ℝ)^d) (hcut : d^100 < j)
    (hret : cutoffInnovationLaw (by omega : 0 < d) μ {w |
      ‖(sampledCutoffRun (unitVolumeRadius d) config (0,∅) w j).1‖ ≤
        unitVolumeRadius d * (j : ℝ)^(1/4 : ℝ)} ≤ ENNReal.ofReal (((j : ℝ)^10)⁻¹)) :
    cutoffInnovationLaw (by omega : 0 < d) μ {w |
      (sampledCutoffRun (unitVolumeRadius d) config (s.1,∅) w j).1 ∈ s.2} ≤
      ENNReal.ofReal ((((d : ℝ)^100)⁻¹ + 16*0.55^d) * ((j : ℝ)^2)⁻¹) := by
  let a := unitVolumeRadius d
  let r := (j : ℝ)^(1/4 : ℝ)
  let π := cutoffInnovationLaw (by omega : 0 < d) μ
  let Z := fun w => (sampledCutoffRun a config (0,∅) w j).1
  let ν := π.map Z
  let := uniformDirection_probability (by omega : 0 < d)
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : ℕ => μ.prod (uniformDirection d))))
  have hZ : Measurable Z := (cutoffRun_measurable a 0 MeasurableSet.empty
    (fun i => hc.comp (measurable_fst.comp (measurable_pi_apply i)))
    (fun i => measurable_snd.comp (measurable_pi_apply i)) j).1
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have hiso : OrthogonallyInvariant ν := cutoff_endpoint_isotropic (by omega) a hp hc j
  have hgeom : ∃ (W : Path d) (k : ℕ), s.2 = openSearchHistory W k ∧ sparsePositions a H W k ∧
      ∀ i < k, dist (W i) (W (i+1)) ≤ 1.05*a := by
    obtain ⟨x,q,θ,n,rfl,hs'⟩ := hs
    obtain ⟨W,k,hF,hW,hjump,_⟩ := cutoffRun_active_geometry (unitVolumeRadius_pos d).le x q θ n hs'
    exact ⟨W,k,hF,hW,hjump⟩
  obtain ⟨W,k,hF,hW,hjump⟩ := hgeom
  obtain ⟨hr,_,hang⟩ := fourth_root_sparse_bounds hd hj hH
  have hfar := isotropic_far_sparse_hit (by omega : 5 ≤ d) hiso W le_rfl (unitVolumeRadius_pos d)
    hW hjump s.1 hr
  let E := {z : Space d | s.1+z ∈ s.2 ∧ r*a < ‖z‖}
  have hFmeas : MeasurableSet s.2 := by
    rw [hF]
    exact (measurableSet_openSearchHistory k).preimage (measurable_const.prodMk measurable_id)
  have hE : MeasurableSet E := (hFmeas.preimage (measurable_const.add measurable_id)).inter
    (measurableSet_lt measurable_const measurable_id.norm)
  have hmass : π (Z ⁻¹' E) ≤ ENNReal.ofReal (16*0.55^d*((j : ℝ)^2)⁻¹) := by
    rw [← Measure.map_apply hZ hE]
    change ν {z | s.1+z ∈ s.2 ∧ r*a < ‖z‖} ≤ _
    rw [hF]
    exact hfar.trans (ENNReal.ofReal_le_ofReal hang)
  have hsub : {w | (sampledCutoffRun a config (s.1,∅) w j).1 ∈ s.2} ⊆
      {w | ‖Z w‖ ≤ a*r} ∪ Z ⁻¹' E := by
    intro w hw
    by_cases h : ‖Z w‖ ≤ a*r
    · exact Or.inl h
    · have he : (sampledCutoffRun a config (s.1,∅) w j).1 = s.1 + Z w :=
        congrArg Prod.fst (fresh_cutoff_translate a s.1 (fun i => config (w i).1) (fun i => (w i).2) j)
      exact Or.inr ⟨he ▸ hw, by rw [mul_comm]; exact lt_of_not_ge h⟩
  apply ((measure_mono (μ := π) hsub).trans (measure_union_le _ _)).trans
  apply (add_le_add hret hmass).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hdj : (d : ℝ)^100 ≤ j := by exact_mod_cast hcut.le
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have h8 : (d : ℝ)^100 ≤ (j : ℝ)^8 := hdj.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hj₁ (by norm_num : 1 ≤ 8))
  have hten : ((j : ℝ)^10)⁻¹ ≤ ((d : ℝ)^100)⁻¹*((j : ℝ)^2)⁻¹ := by
    rw [← mul_inv_rev, show (j : ℝ)^10 = (j : ℝ)^2*j^8 by ring]
    have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h8 (by positivity))
  linarith

/-- The manuscript's Lemma 2.2 in physical units. The fresh walk starts at
the observed tip. With probability at least seven eighths, every relative
increment in the prescribed horizon agrees on the common innovation stream. -/
theorem sparse_history_cutoff_coupling.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ h₁ : ℝ, h₁ ≤ h₀ → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ n : ℕ, let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ {s : Space d × Set (Space d)}, SparseCutoffState a (Real.exp (h₁*d)) s →
      ∀ m ≤ n-1, (7/8 : ℝ≥0∞) ≤ π {w | ∀ i < m, (Y s w (i+1)).1 - (Y s w i).1 =
        (Y (s.1,∅) w (i+1)).1 - (Y (s.1,∅) w i).1} := by
  obtain ⟨c,b,hc₀,hb,hearly⟩ := short_time_cutoff_agreement.{u}
  let K := ∑' j : ℕ, ((j : ℝ)^2)⁻¹
  have hK : 0 ≤ K := tsum_nonneg fun _ => by positivity
  have hretlim : Tendsto (fun d : ℕ => ((d : ℝ)^100)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 100 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hanglim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 0.55)
    (by norm_num : (0.55 : ℝ) < 1)
  have helim : Tendsto (fun d : ℕ => Real.exp (-c*d)) atTop (𝓝 0) := by
    simpa only [mul_comm (-c), Real.exp_nat_mul] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc₀))
  have hlim : Tendsto (fun d : ℕ => Real.exp (-c*d) + (((d : ℝ)^100)⁻¹ + 16*0.55^d)*K) atTop (𝓝 0) := by
    simpa using helim.add ((hretlim.add (hanglim.const_mul 16)).mul_const K)
  refine ⟨min b (Real.log 1.01), lt_min hb (Real.log_pos (by norm_num)), ?_⟩
  filter_upwards [hearly, eventually_ge_atTop 32,
    hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1/8)] with d he hd32 hsmall
  intro hd h₁ hh Ω _ μ _ config hp hc n a Y π hret s hs m hm
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : ℕ => μ.prod (uniformDirection d))))
  let D (i : ℕ) := {w | (Y s w (i+1)).1 - (Y s w i).1 ≠ (Y (s.1,∅) w (i+1)).1 - (Y (s.1,∅) w i).1}
  let J := Finset.Ioc (d^100) m
  let A (j : ℕ) := {w | (Y (s.1,∅) w j).1 ∈ s.2}
  have h₀ := he hd h₁ (hh.trans (min_le_left _ _)) hp hc hs (d^100) le_rfl
  have hH : Real.exp (h₁*d) ≤ (1.01 : ℝ)^d := by
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 1.01)] using Real.exp_le_exp.mpr (hh.trans (min_le_right _ _))
  have hterm (j : ℕ) (hj : j ∈ J) : π (A j) ≤
      ENNReal.ofReal ((((d : ℝ)^100)⁻¹ + 16*0.55^d)*((j : ℝ)^2)⁻¹) := by
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ioc.mp hj
    have hmin : 65536 ≤ d^100 := (by norm_num : 65536 ≤ 32^100).trans (Nat.pow_le_pow_left hd32 _)
    exact cutoff_late_visit hd32 (hmin.trans hj₁.le) hp hc hs hH hj₁ (hret j hj₁.le (by omega))
  have hsum := (measure_biUnion_finset_le (μ := π) J A).trans (Finset.sum_le_sum hterm)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum] at hsum
  have hlate : π (⋃ j ∈ J, A j) ≤ ENNReal.ofReal ((((d : ℝ)^100)⁻¹ + 16*0.55^d)*K) :=
    hsum.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).sum_le_tsum J (fun _ _ => by positivity)) (by positivity)))
  have hsub : ∀ᵐ w ∂π, (∃ i < m, w ∈ D i) →
      w ∈ ({w | ∃ i < d^100, w ∈ D i} ∪ ⋃ j ∈ J, A j) := by
    filter_upwards [cutoff_fallback_not_atom hd (unitVolumeRadius_pos d).le hp] with w hw
    intro hbad
    rcases cutoff_first_difference a s (fun i => config (w i).1) (fun i => (w i).2) hw m (d^100) hbad with he | ⟨j,hj,hjA⟩
    · exact Or.inl he
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,hjA⟩)
  have h18 : ENNReal.ofReal (1/8 : ℝ) = (1/8 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hbad : π {w | ∃ i < m, w ∈ D i} ≤ (1/8 : ℝ≥0∞) := by
    apply ((measure_mono_ae (s := {w | ∃ i < m, w ∈ D i}) hsub).trans (measure_union_le _ _)).trans
    apply (add_le_add h₀ hlate).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_le_ofReal hsmall.le).trans_eq h18
  have hF := hs.measurableHistory
  have hY (st : Space d × Set (Space d)) (h : MeasurableSet st.2) (i : ℕ) :
      Measurable (fun w => (Y st w i).1) := (cutoffRun_measurable a st.1 h
        (fun k => hc.comp (measurable_fst.comp (measurable_pi_apply k)))
        (fun k => measurable_snd.comp (measurable_pi_apply k)) i).1
  have hgood : MeasurableSet {w | ∀ i < m, w ∉ D i} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => ?_))
    exact (measurableSet_eq_fun ((hY s hF _).sub (hY s hF _))
      ((hY (s.1,∅) MeasurableSet.empty _).sub (hY (s.1,∅) MeasurableSet.empty _))).compl.compl
  have hcompl : {w | ∀ i < m, w ∉ D i}ᶜ = {w | ∃ i < m, w ∈ D i} := by ext; simp
  rw [← hcompl, prob_compl_eq_one_sub hgood] at hbad
  have hgoodbound : (7/8 : ℝ≥0∞) ≤ π {w | ∀ i < m, w ∉ D i} := by
    have h : (1 : ℝ≥0∞) - 1/8 ≤ π {w | ∀ i < m, w ∉ D i} :=
      tsub_le_iff_left.mpr (tsub_le_iff_right.mp hbad)
    apply le_trans _ h
    have heq : ENNReal.ofReal (1-1/8 : ℝ) = (1 : ℝ≥0∞) - 1/8 := by
      rw [ENNReal.ofReal_sub 1 (by norm_num), ENNReal.ofReal_one, h18]
    rw [← heq, show (1-1/8 : ℝ) = 7/8 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  simpa only [D, mem_ofPred_eq, not_not] using hgoodbound

end Capacity.Paper62
