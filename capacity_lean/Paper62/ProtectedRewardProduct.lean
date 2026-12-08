import Paper62.ProtectedRewardRace
import Paper62.ProtectedCutoffValue

/-! One completed global query with arbitrary Borel continuation
rewards in [0,1]. The upper bound optimizes the actual expected
local reward over feasible cutoffs. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

private theorem projected_reward_nonneg {d : ℕ} (U : Set (Space d)) (c : Space d) (L : ℝ≥0)
    {g : Space d → ℝ} {h : ℝ → ℝ} (hg : ∀ w, 0 ≤ g w) (hh : ∀ r, 0 ≤ h r) (o : QueryOutcome d) :
    0 ≤ projectedQueryReward U c L g h o := by
  cases o with
  | inl w => by_cases hw : w ∈ U <;> simp [projectedQueryReward,hw,hg,hh]
  | inr u => exact hh L

theorem local_query_expected_reward {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) {U : Set (Space d)} (hU : MeasurableSet U) (hu : Bornology.IsBounded U)
    (c : Space d) (l : ℝ≥0) {g : Space d → ℝ} {h : ℝ → ℝ} (mg : Measurable g) (mh : Measurable h)
    (hg : ∀ w, g w ∈ Icc 0 1) (hh : ∀ r, h r ∈ Icc 0 1) :
    (∫ ω, projectedQueryReward U c l g h (protectedSearch U c l (cfg ω)) ∂μ) =
      survivingQueryReward U c h l + (winningRadiusMeasure U c g).real (Ioc 0 l) := by
  let : IsFiniteMeasure (winningRadiusMeasure U c g) := winningRadiusMeasure_finite hU hu c g (fun w _ => (hg w).2)
  have H := protected_reward_race hp hc hd ({()} : Finset Unit) (fun _ => U) (fun _ => hU)
    (by simp) c l (fun _ => g) (fun _ => h) (fun _ => mg) (fun _ => mh)
  have hv : (∫⁻ ω, ENNReal.ofReal (projectedQueryReward U c l g h (protectedSearch U c l (cfg ω))) ∂μ) =
      ENNReal.ofReal (survivingQueryReward U c h l) + winningRadiusMeasure U c g (Ioc 0 l) := by
    simpa [iUnion_const] using H
  have mo : Measurable (fun w => protectedSearch U c l (cfg w)) := measurable_protectedSearch (U := fun _ => U)
    hc (hU.preimage measurable_snd) measurable_const measurable_const
  have mf := (measurable_projectedQueryReward hU c l mg mh).comp mo
  have hn := projected_reward_nonneg U c l (fun w => (hg w).1) (fun r => (hh r).1)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun w => hn (protectedSearch U c l (cfg w)))
    mf.aestronglyMeasurable,hv,ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal (show 0 ≤ survivingQueryReward U c h l from mul_nonneg (Real.exp_pos _).le (hh l).1)]
  rfl

private theorem winning_radius_feasible_ae {d : ℕ} (U : Set (Space d)) (c : Space d) (g : Space d → ℝ)
    {K : Set ℝ} (hK : MeasurableSet K) (h : ∀ w ∈ U, dist c w ∈ K) :
    ∀ᵐ r ∂winningRadiusMeasure U c g, r ∈ K := by
  apply ae_iff.mpr
  change winningRadiusMeasure U c g Kᶜ = 0
  rw [winningRadiusMeasure_apply _ _ _ hK.compl]
  have he : (dist c) ⁻¹' Kᶜ ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => hw.1 (h w hw.2)
  rw [he]
  simp

/-- Expected product after a single search on the actual Poisson
cloud. Each local supremum optimizes its full weighted expectation,
including the reward after a miss at the recorded stopping radius. -/
theorem protected_query_reward_product {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (I : Finset ι) (U : ι → Set (Space d)) (hU : ∀ i, MeasurableSet (U i))
    (hu : ∀ i, Bornology.IsBounded (U i)) (hdj : (I : Set ι).PairwiseDisjoint U)
    (c : Space d) (L : ℝ≥0) (K : ι → Set ℝ) (hK : ∀ i, MeasurableSet (K i))
    (hpos : ∀ i, K i ⊆ Ici 0) (hout : ∀ i ∈ I, (L:ℝ) ∈ K i)
    (hother : ∀ i ∈ I, ∀ j ∈ I.erase i, ∀ w ∈ U i, dist c w ∈ K j)
    (g : ι → Space d → ℝ) (h : ι → ℝ → ℝ) (mg : ∀ i, Measurable (g i)) (mh : ∀ i, Measurable (h i))
    (hg : ∀ i w, g i w ∈ Icc 0 1) (hh : ∀ i r, h i r ∈ Icc 0 1) :
    let O (ω : Ω) := protectedSearch (⋃ j ∈ I, U j) c L (cfg ω)
    (∫ ω, ∏ j ∈ I, projectedQueryReward (U j) c L (g j) (h j) (O ω) ∂μ) ≤
      ∏ i ∈ I, sSup ((fun l : ℝ≥0 => ∫ ω, projectedQueryReward (U i) c l (g i) (h i)
        (protectedSearch (U i) c l (cfg ω)) ∂μ) '' {l : ℝ≥0 | (l:ℝ) ∈ K i}) := by
  intro O
  let ν (i : ι) := winningRadiusMeasure (U i) c (g i)
  let b (i : ι) := survivingQueryReward (U i) c (h i)
  let F (i : ι) := ongoingCutoffValue (K i) (b i) (ν i)
  let _ (i : ι) : IsFiniteMeasure (ν i) := winningRadiusMeasure_finite (hU i) (hu i) c _ (fun w _ => (hg i w).2)
  have hb (i : ι) (r : ℝ) : b i r ∈ Icc 0 1 := ⟨mul_nonneg (Real.exp_pos _).le (hh i r).1,
    (mul_le_of_le_one_right (Real.exp_pos _).le (hh i r).2).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))⟩
  have hstop (i : ι) {r : ℝ} (hr : r ∈ K i) : b i r ≤ F i r := by
    simpa only [Ioc_self,measureReal_empty,add_zero] using cutoff_reward_le_ongoing (K i) (b i) (ν i)
      (fun l _ => (hb i l).2) hr (le_refl r)
  have hnon (i : ι) (hi : i ∈ I) {r : ℝ} (hr : r ∈ Icc 0 (L:ℝ)) : 0 ≤ F i r :=
    (add_nonneg (hb i L).1 measureReal_nonneg).trans
      (cutoff_reward_le_ongoing (K i) (b i) (ν i) (fun l _ => (hb i l).2) (hout i hi) hr.2)
  have hanti (i : ι) (hi : i ∈ I) : AntitoneOn (F i) (Icc 0 (L:ℝ)) := fun _ _ _ ht hrt =>
    (le_add_of_nonneg_right measureReal_nonneg).trans (ongoingCutoffValue_interval _ _ (ν i)
      (fun l _ => (hb i l).2) hrt ⟨L,hout i hi,ht.2⟩)
  let G (i : ι) (r : ℝ) := ∏ j ∈ I.erase i, F j r
  let T (i : ι) := ∫ r in Ioc 0 (L:ℝ), G i r ∂ν i
  have gn (i : ι) : ∀ᵐ r ∂(ν i).restrict (Ioc 0 (L:ℝ)), 0 ≤ G i r :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
      Finset.prod_nonneg fun j hj => hnon j (Finset.mem_of_mem_erase hj) (Ioc_subset_Icc_self hr)
  have ht (i : ι) (hi : i ∈ I) :
      (∫⁻ r in Ioc 0 (L:ℝ), ∏ j ∈ I.erase i, ENNReal.ofReal (b j r) ∂ν i) ≤ ENNReal.ofReal (T i) := by
    have ha : AntitoneOn (G i) (Icc 0 (L:ℝ)) := fun a ha t ht hat =>
      Finset.prod_le_prod (fun j hj => hnon j (Finset.mem_of_mem_erase hj) ht)
        (fun j hj => hanti j (Finset.mem_of_mem_erase hj) ha ht hat)
    rw [show ENNReal.ofReal (T i) = ∫⁻ r in Ioc 0 (L:ℝ), ENNReal.ofReal (G i r) ∂ν i from
      ofReal_integral_eq_lintegral_ofReal ((ha.integrableOn_isCompact (μ := ν i) isCompact_Icc).mono_set Ioc_subset_Icc_self) (gn i)]
    have feas : ∀ᵐ r ∂ν i, ∀ j ∈ I.erase i, r ∈ K j := (I.erase i).eventually_all.mpr fun j hj =>
      winning_radius_feasible_ae (U i) c (g i) (hK j) (hother i hi j hj)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae feas,ae_restrict_mem measurableSet_Ioc] with r hr ht
    rw [show ENNReal.ofReal (G i r) = ∏ j ∈ I.erase i, ENNReal.ofReal (F j r) from
      ENNReal.ofReal_prod_of_nonneg (fun j hj => hnon j (Finset.mem_of_mem_erase hj) (Ioc_subset_Icc_self ht))]
    exact Finset.prod_le_prod' fun j hj => ENNReal.ofReal_le_ofReal (hstop j (hr j hj))
  let J := ∏ j ∈ I, F j L
  have hnJ : 0 ≤ J := Finset.prod_nonneg fun j hj => hnon j hj ⟨L.2,le_rfl⟩
  have hnT (i : ι) : 0 ≤ T i := integral_nonneg_of_ae (gn i)
  let q (j : ι) := projectedQueryReward (U j) c L (g j) (h j)
  have mq (j : ι) : Measurable (q j) := measurable_projectedQueryReward (hU j) c L (mg j) (mh j)
  have qn (j : ι) (o : QueryOutcome d) : 0 ≤ q j o :=
    projected_reward_nonneg _ _ _ (fun w => (hg j w).1) (fun r => (hh j r).1) o
  have mo : Measurable O := measurable_protectedSearch (U := fun _ => ⋃ j ∈ I, U j) hc
    ((I.measurableSet_biUnion fun i _ => hU i).preimage measurable_snd) measurable_const measurable_const
  have mp : Measurable (fun ω => ∏ j ∈ I, q j (O ω)) := Finset.measurable_fun_prod _ fun j _ => (mq j).comp mo
  have he : (∫ ω, ∏ j ∈ I, q j (O ω) ∂μ) ≤ J + ∑ i ∈ I, T i := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω =>
      Finset.prod_nonneg fun j (_ : j ∈ I) => qn j (O ω)) mp.aestronglyMeasurable]
    apply ENNReal.toReal_le_of_le_ofReal (add_nonneg hnJ (Finset.sum_nonneg fun i _ => hnT i))
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun j (_ : j ∈ I) => qn j _)]
    rw [protected_reward_race hp hc hd I U hU hdj c L g h mg mh,
      ENNReal.ofReal_add hnJ (Finset.sum_nonneg fun i (_ : i ∈ I) => hnT i),
      ENNReal.ofReal_sum_of_nonneg (fun i (_ : i ∈ I) => hnT i)]
    apply add_le_add _ (Finset.sum_le_sum ht)
    rw [show ENNReal.ofReal J = ∏ j ∈ I, ENNReal.ofReal (F j L) from
      ENNReal.ofReal_prod_of_nonneg (fun j hj => hnon j hj ⟨L.2,le_rfl⟩)]
    exact Finset.prod_le_prod' fun j hj => ENNReal.ofReal_le_ofReal (hstop j (hout j hj))
  apply he.trans
  apply (protected_cutoff_product_bound hd I U hU hu c g (fun i w _ => (hg i w).2) K b
    (fun i l _ => hb i l) L.2 (fun i hi => ⟨L,hout i hi,le_rfl⟩)).trans_eq
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨⟨r,hr.2⟩,hr.1,local_query_expected_reward hp hc hd (hU i) (hu i) c ⟨r,hr.2⟩ (mg i) (mh i) (hg i) (hh i)⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨l,⟨hl,hpos i hl⟩,(local_query_expected_reward hp hc hd (hU i) (hu i) c l (mg i) (mh i) (hg i) (hh i)).symm⟩

end Capacity.Paper62
