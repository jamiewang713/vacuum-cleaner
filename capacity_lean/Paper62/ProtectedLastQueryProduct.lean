import Paper62.ProtectedWinnerIntegral
import Paper62.ProtectedPlay

/-! The one-query case of the protected product estimate for terminal
record events. All probabilities, including the single-region suprema,
refer to actual clipped searches on a unit Poisson cloud. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

private theorem cutoffAcceptance_bounds {d : ℕ} (U : Set (Space d)) (c : Space d)
    (H : Set ℝ) (r : ℝ) : 0 ≤ cutoffAcceptance U c H r ∧ cutoffAcceptance U c H r ≤ 1 := by
  by_cases hr : r ∈ H
  · simpa [cutoffAcceptance,hr] using
      (show 0 ≤ Real.exp (-volume.real (U ∩ closedBall c r)) ∧
          Real.exp (-volume.real (U ∩ closedBall c r)) ≤ 1 from
        ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)⟩)
  · simp [cutoffAcceptance,hr]

/-- At a fixed center and observed past, test each projected completed
record. The global acceptance probability is bounded by the product
of the optimal single-region probabilities at that center. The outside
cutoff and the distance to a winner in another region must be feasible
local cutoffs. These conditions allow interior starting centers. -/
theorem protected_last_query_product {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (I : Finset ι) (U : ι → Set (Space d)) (hU : ∀ i, MeasurableSet (U i))
    (hu : ∀ i, Bornology.IsBounded (U i)) (hdj : (I : Set ι).PairwiseDisjoint U)
    (c : Space d) (L : ℝ≥0) (A : ι → Set (Space d)) (hA : ∀ i, MeasurableSet (A i))
    (H K : ι → Set ℝ) (hH : ∀ i, MeasurableSet (H i)) (hK : ∀ i, MeasurableSet (K i))
    (hpos : ∀ i, K i ⊆ Ici 0) (hout : ∀ i ∈ I, (L:ℝ) ∈ K i)
    (hother : ∀ i ∈ I, ∀ j ∈ I.erase i, ∀ w ∈ U i, dist c w ∈ K j) :
    let O (ω : Ω) := protectedSearch (⋃ j ∈ I, U j) c L (cfg ω)
    μ.real {ω | ∀ i ∈ I, let q := (queryRecord c L (O ω)).project (U i)
      q.outcome ∈ acceptsLastQuery (A i) (H i) q.radius} ≤
      ∏ i ∈ I, sSup ((fun l : ℝ≥0 => μ.real {ω | protectedSearch (U i) c l (cfg ω) ∈
        acceptsLastQuery (A i) (H i) l}) '' {l : ℝ≥0 | (l:ℝ) ∈ K i}) := by
  intro O
  let := hp.isProbabilityMeasure
  let ν (i : ι) := winningRadiusMeasure (U i) c ((A i).indicator (fun _ => 1))
  let b (i : ι) := cutoffAcceptance (U i) c (H i)
  let F (i : ι) := ongoingCutoffValue (K i) (b i) (ν i)
  let T (i : ι) := ⋂ j ∈ I.erase i, H j ∩ K j
  let win (i : ι) := {ω | ∃ w ∈ ((dist c) ⁻¹' T i ∩ A i) ∩ U i, O ω = Sum.inl w}
  let miss := {ω | O ω = Sum.inr () ∧ ∀ j ∈ I, (L:ℝ) ∈ H j}
  have mt (i : ι) : MeasurableSet (T i) := (I.erase i).measurableSet_biInter fun j _ => (hH j).inter (hK j)
  have hg (i : ι) (w : Space d) (_ : w ∈ U i) : (A i).indicator (fun _ => (1:ℝ)) w ≤ 1 := by
    by_cases h : w ∈ A i <;> simp [h]
  let _ (i : ι) : IsFiniteMeasure (ν i) := winningRadiusMeasure_finite (hU i) (hu i) c _ (hg i)
  have hb (i : ι) (r : ℝ) := cutoffAcceptance_bounds (U i) c (H i) r
  have hpay (i : ι) {r : ℝ} (hr : r ∈ K i) : b i r ≤ F i r := by
    simpa only [Ioc_self,measureReal_empty,add_zero] using
      cutoff_reward_le_ongoing (K i) (b i) (ν i) (fun l _ => (hb i l).2) hr (le_refl r)
  have hnon (i : ι) (hi : i ∈ I) {r : ℝ} (hr : r ∈ Icc 0 (L:ℝ)) : 0 ≤ F i r :=
    (add_nonneg (hb i L).1 measureReal_nonneg).trans
      (cutoff_reward_le_ongoing (K i) (b i) (ν i) (fun l _ => (hb i l).2) (hout i hi) hr.2)
  have hanti (i : ι) (hi : i ∈ I) : AntitoneOn (F i) (Icc 0 (L:ℝ)) := by
    intro r _ t ht hrt
    exact (le_add_of_nonneg_right measureReal_nonneg).trans (ongoingCutoffValue_interval _ _ (ν i)
      (fun l _ => (hb i l).2) hrt ⟨L,hout i hi,ht.2⟩)
  have hwinner (i : ι) (hi : i ∈ I) : μ.real (win i) ≤
      ∫ r in Ioc 0 (L:ℝ), ∏ j ∈ I.erase i, F j r ∂ν i := by
    let G (r : ℝ) := ∏ j ∈ I.erase i, F j r
    have hG : AntitoneOn G (Icc 0 (L:ℝ)) := fun a ha t ht hat =>
      Finset.prod_le_prod (fun j hj => hnon j (Finset.mem_of_mem_erase hj) ht)
        (fun j hj => hanti j (Finset.mem_of_mem_erase hj) ha ht hat)
    have gn : ∀ᵐ r ∂(ν i).restrict (Ioc 0 (L:ℝ)), 0 ≤ G r :=
      (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        Finset.prod_nonneg fun j hj => hnon j (Finset.mem_of_mem_erase hj) (Ioc_subset_Icc_self hr)
    change (μ (win i)).toReal ≤ ∫ r in Ioc 0 (L:ℝ), G r ∂ν i
    apply ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae gn)
    rw [ofReal_integral_eq_lintegral_ofReal ((hG.integrableOn_isCompact (μ := ν i) isCompact_Icc).mono_set
      Ioc_subset_Icc_self) gn,protected_race_radius_integral hp hd I U hU hdj c L hi (hA i) (mt i)]
    apply le_trans _ (lintegral_mono' (Measure.restrict_mono (inter_subset_left (t := T i)) le_rfl) le_rfl)
    apply setLIntegral_mono' (measurableSet_Ioc.inter (mt i))
    intro r hr
    rw [ENNReal.ofReal_prod_of_nonneg (fun j hj => hnon j (Finset.mem_of_mem_erase hj) (Ioc_subset_Icc_self hr.1))]
    apply Finset.prod_le_prod' (fun j hj => ?_)
    have hmem : r ∈ H j ∩ K j := mem_iInter₂.mp hr.2 j hj
    apply ENNReal.ofReal_le_ofReal
    have eqb : b j r = Real.exp (-volume.real (ball c r ∩ U j)) := by
      rw [show b j r = _ from indicator_of_mem hmem.1 _,inter_comm (U j),Measure.real,
        marked_closedBall_volume_eq_ball hd]
      rfl
    exact eqb ▸ hpay j hmem.2
  have hmiss : μ.real miss ≤ ∏ j ∈ I, F j L := by
    by_cases ha : ∀ j ∈ I, (L:ℝ) ∈ H j
    · have he : miss = {ω | O ω = Sum.inr ()} := by
        ext w
        exact ⟨And.left,fun h => ⟨h,ha⟩⟩
      change (μ miss).toReal ≤ _
      rw [he,protected_race_no_hit hp I U (fun j _ => hU j) hdj,ENNReal.toReal_prod]
      apply Finset.prod_le_prod (fun j _ => ENNReal.toReal_nonneg) (fun j hj => ?_)
      simpa only [b,cutoffAcceptance,indicator_of_mem (ha j hj),inter_comm (U j),
        ENNReal.toReal_ofReal (Real.exp_pos _).le] using hpay j (hout j hj)
    · have he : miss = ∅ := by ext w; simp [miss,ha]
      rw [he,measureReal_empty]
      exact Finset.prod_nonneg fun j hj => hnon j hj ⟨L.2,le_rfl⟩
  have hcover : {ω | ∀ i ∈ I, let q := (queryRecord c L (O ω)).project (U i)
      q.outcome ∈ acceptsLastQuery (A i) (H i) q.radius} ⊆ miss ∪ ⋃ i ∈ I, win i := by
    intro ω hω
    cases he : O ω with
    | inr u =>
      cases u
      exact Or.inl ⟨he,fun j hj => by simpa [he,queryRecord,ProtectedQuery.project,
        ProtectedQuery.outcome,acceptsLastQuery] using hω j hj⟩
    | inl w =>
      have hw := (protectedSearch_hit_spec he).1.1.2.1
      obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp hw
      right
      refine mem_iUnion₂.mpr ⟨i,hi,?_⟩
      refine ⟨w,⟨⟨?_,?_⟩,hw⟩,he⟩
      · refine mem_iInter₂.mpr fun j hj => ⟨?_,hother i hi j hj w hw⟩
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have hnot := (Set.disjoint_left.mp (hdj hi (Finset.mem_of_mem_erase hj) hne)) hw
        simpa [he,queryRecord,ProtectedQuery.project,ProtectedQuery.outcome,acceptsLastQuery,hnot]
          using hω j (Finset.mem_of_mem_erase hj)
      · simpa [he,queryRecord,ProtectedQuery.project,ProtectedQuery.outcome,acceptsLastQuery,hw] using hω i hi
  apply (measureReal_mono hcover).trans
  apply (measureReal_union_le ..).trans
  apply (add_le_add hmiss ((measureReal_biUnion_finset_le I win).trans (Finset.sum_le_sum hwinner))).trans
  apply (protected_cutoff_product_bound hd I U hU hu c _ hg K b (fun i r _ => hb i r)
    L.2 (fun i hi => ⟨L,hout i hi,le_rfl⟩)).trans_eq
  exact Finset.prod_congr rfl fun i _ => last_query_cutoff_supremum hp hc hd (hU i) (hA i) c (H i) (K i) (hpos i)

end Capacity.Paper62
