import Paper62.ProtectedRewardProduct
import Paper62.ProtectedHistorySpace

/-! The one-step product inequality with a fixed past. The local
record keeps the common stopping radius, including in regions where
the winner was exterior. Values may be measurable in the completion
of each record law, as happens after optimization over local actions. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

private theorem record_reward_projection {d : ℕ} {U D : Set (Space d)} (c : Space d) (L : ℝ≥0)
    (f : ProtectedQuery d → ℝ) (o : QueryOutcome d)
    (hs : ∀ w, o = .inl w → (w ∈ U ↔ w ∈ D)) :
    projectedQueryReward U c L (fun w => f (queryRecord c 0 (.inl w)))
      (fun r => f (queryRecord c r.toNNReal (.inr ()))) o = f ((queryRecord c L o).project D) := by
  cases o with
  | inr u => simp [projectedQueryReward,ProtectedQuery.project,queryRecord]
  | inl w =>
    have hr : (dist c w).toNNReal = nndist c w := NNReal.eq (Real.coe_toNNReal _ dist_nonneg)
    by_cases hw : w ∈ D <;> simp [projectedQueryReward,queryRecord,ProtectedQuery.project,hs w rfl,hw,hr]

private theorem record_reward_local {d : ℕ} (U : Set (Space d)) (c : Space d) (l : ℝ≥0)
    (f : ProtectedQuery d → ℝ) (q : Configuration d) :
    projectedQueryReward U c l (fun w => f (queryRecord c 0 (.inl w)))
      (fun r => f (queryRecord c r.toNNReal (.inr ()))) (protectedSearch U c l q) =
      f (queryRecord c l (protectedSearch U c l q)) := by
  cases he : protectedSearch U c l q with
  | inr u => simp [projectedQueryReward,queryRecord]
  | inl w => simp [projectedQueryReward,queryRecord,(protectedSearch_hit_spec he).1.1.2.1]

/-- Optimal expected reward at a fixed center, for the unseen part
of the local domain and the cutoffs allowed by its exterior. -/
def recordCutoffValue {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cfg : Ω → Configuration d) (D U : Set (Space d)) (c : Space d) (f : ProtectedQuery d → ℝ) : ℝ :=
  sSup ((fun l : ℝ≥0 => ∫ ω, f (queryRecord c l (protectedSearch U c l (cfg ω))) ∂μ) ''
    {l : ℝ≥0 | (l:ℝ) ∈ feasibleQueryRadii D c})

private theorem protected_record_borel_product {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (I : Finset ι) (D U : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i))
    (hU : ∀ i, MeasurableSet (U i)) (hu : ∀ i, Bornology.IsBounded (U i)) (sub : ∀ i, U i ⊆ D i)
    (hdj : (I : Set ι).PairwiseDisjoint D) (c : Space d) (L : ℝ≥0)
    (hl : ∀ i ∈ I, (L:ℝ) ∈ feasibleQueryRadii (D i) c)
    (f : ι → ProtectedQuery d → ℝ) (mf : ∀ i, Measurable (f i)) (hf : ∀ i q, f i q ∈ Icc 0 1) :
    let O (ω : Ω) := protectedSearch (⋃ j ∈ I, U j) c L (cfg ω)
    (∫ ω, ∏ j ∈ I, f j ((queryRecord c L (O ω)).project (D j)) ∂μ) ≤
      ∏ j ∈ I, recordCutoffValue μ cfg (D j) (U j) c (f j) := by
  intro O
  let g (i : ι) (w : Space d) := f i (queryRecord c 0 (.inl w))
  let h (i : ι) (r : ℝ) := f i (queryRecord c r.toNNReal (.inr ()))
  have m₁ (i : ι) : Measurable (g i) := (mf i).comp
    (ProtectedQuery.measurable_record measurable_const measurable_const measurable_inl)
  have m₂ (i : ι) : Measurable (h i) := (mf i).comp
    (ProtectedQuery.measurable_record measurable_const measurable_real_toNNReal measurable_const)
  have hprod := protected_query_reward_product hp hc hd I U hU hu
    (fun i hi j hj hij => (hdj hi hj hij).mono (sub i) (sub j)) c L
    (fun i => feasibleQueryRadii (D i) c) (fun i => measurableSet_feasibleQueryRadii (hD i) c)
    (fun _ _ hr => hr.1) hl (fun i hi j hj w hw => ⟨dist_nonneg,fun _ => ⟨w,
      Set.disjoint_left.mp (hdj hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) (sub i hw),rfl⟩⟩)
    g h m₁ m₂ (fun i _ => hf i _) (fun i _ => hf i _)
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))) (hprod.trans_eq ?_)
  · apply Finset.prod_congr rfl
    intro i hi
    apply (record_reward_projection c L (f i) (O ω) ?_).symm
    intro w he
    refine ⟨fun hw => sub i hw,fun hwi => ?_⟩
    obtain ⟨j,hj,hwj⟩ := mem_iUnion₂.mp (protectedSearch_hit_spec he).1.1.2.1
    by_cases hij : i = j
    · exact hij ▸ hwj
    · exact (Set.disjoint_left.mp (hdj hi hj hij) hwi (sub j hwj)).elim
  · dsimp only [recordCutoffValue]
    simp_rw [show ∀ i l q, projectedQueryReward (U i) c l (g i) (h i) (protectedSearch (U i) c l q) =
      f i (queryRecord c l (protectedSearch (U i) c l q)) from fun i l q => record_reward_local _ _ l _ q]

/-- An everywhere minorant, equal to the payoff under the specified
law. Domination continues to hold under all the alternative local
cutoff laws, which may charge different null sets. -/
theorem measurable_reward_minorant {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : AEMeasurable f μ) (hn : ∀ x, 0 ≤ f x) :
    ∃ b : X → ℝ, Measurable b ∧ (∀ x, 0 ≤ b x ∧ b x ≤ f x) ∧ b =ᵐ[μ] f := by
  obtain ⟨N,hN,mN,zN⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  let b := Nᶜ.indicator (hf.mk f)
  have he (x : X) (hx : x ∉ N) : f x = hf.mk f x := by
    by_contra hn'
    exact hx (hN hn')
  refine ⟨b,hf.measurable_mk.indicator mN.compl,fun x => ?_,?_⟩
  · by_cases hx : x ∈ N
    · simpa [b,hx] using hn x
    · simp [b,hx,← he x hx,hn x]
  · filter_upwards [ae_iff.mpr (show μ {x | ¬ x ∉ N} = 0 by simpa using zN)] with x hx
    simp [b,hx,← he x hx]

/-- The weighted product estimate on projected records. Universal
measurability of the local rewards suffices even though each
single-region supremum ranges over an uncountable set of cutoffs. -/
theorem protected_record_reward_product {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (I : Finset ι) (D U : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i))
    (hU : ∀ i, MeasurableSet (U i)) (hu : ∀ i, Bornology.IsBounded (U i)) (sub : ∀ i, U i ⊆ D i)
    (hdj : (I : Set ι).PairwiseDisjoint D) (c : Space d) (L : ℝ≥0)
    (hl : ∀ i ∈ I, (L:ℝ) ∈ feasibleQueryRadii (D i) c)
    (f : ι → ProtectedQuery d → ℝ) (mf : ∀ i (ρ : Measure (ProtectedQuery d)), IsProbabilityMeasure ρ →
      AEMeasurable (f i) ρ) (hf : ∀ i q, f i q ∈ Icc 0 1) :
    let O (ω : Ω) := protectedSearch (⋃ j ∈ I, U j) c L (cfg ω)
    (∫ ω, ∏ j ∈ I, f j ((queryRecord c L (O ω)).project (D j)) ∂μ) ≤
      ∏ j ∈ I, recordCutoffValue μ cfg (D j) (U j) c (f j) := by
  intro O
  let := hp.isProbabilityMeasure
  let X (i : ι) (ω : Ω) := (queryRecord c L (O ω)).project (D i)
  have mo : Measurable O := measurable_protectedSearch (U := fun _ => ⋃ i ∈ I, U i) hc
    ((I.measurableSet_biUnion fun i _ => hU i).preimage measurable_snd) measurable_const measurable_const
  have mx (i : ι) : Measurable (X i) := (ProtectedQuery.measurable_project (hD i).measurableSet).comp
    (ProtectedQuery.measurable_record measurable_const measurable_const mo)
  choose b mb hb heb using fun i => measurable_reward_minorant (μ.map (X i))
    (mf i _ (Measure.isProbabilityMeasure_map (mx i).aemeasurable)) (fun q => (hf i q).1)
  let Y (i : ι) (l : ℝ≥0) (ω : Ω) := queryRecord c l (protectedSearch (U i) c l (cfg ω))
  have my (i : ι) (l : ℝ≥0) : Measurable (Y i l) := ProtectedQuery.measurable_record measurable_const
    measurable_const (measurable_protectedSearch (U := fun _ => U i) hc ((hU i).preimage measurable_snd)
      measurable_const measurable_const)
  have fi (i : ι) (l : ℝ≥0) : Integrable (fun ω => f i (Y i l ω)) μ := by
    apply (integrable_const (1:ℝ)).mono'
    · exact ((mf i _ (Measure.isProbabilityMeasure_map (my i l).aemeasurable)).comp_aemeasurable
        (my i l).aemeasurable).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs,abs_of_nonneg (hf i _).1] using (hf i (Y i l ω)).2
  have bound (i : ι) (l : ℝ≥0) : (∫ ω, f i (Y i l ω) ∂μ) ≤ 1 := by
    simpa using integral_mono (fi i l) (integrable_const (1:ℝ)) (fun ω => (hf i (Y i l ω)).2)
  have cmp (i : ι) (l : ℝ≥0) : (∫ ω, b i (Y i l ω) ∂μ) ≤ ∫ ω, f i (Y i l ω) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => (hb i (Y i l ω)).1) (fi i l)
      (Filter.Eventually.of_forall fun ω => (hb i (Y i l ω)).2)
  have bb (i : ι) : BddAbove ((fun l : ℝ≥0 => ∫ ω, b i (Y i l ω) ∂μ) ''
      {l : ℝ≥0 | (l:ℝ) ∈ feasibleQueryRadii (D i) c}) :=
    ⟨1,by rintro _ ⟨l,_,rfl⟩; exact (cmp i l).trans (bound i l)⟩
  have H := protected_record_borel_product hp hc hd I D U hD hU hu sub hdj c L hl b mb
    (fun i q => ⟨(hb i q).1,(hb i q).2.trans (hf i q).2⟩)
  apply le_trans (le_of_eq (integral_congr_ae ?_)) (H.trans (Finset.prod_le_prod ?_ ?_))
  · have he := I.eventually_all.mpr (fun i (_ : i ∈ I) => ae_of_ae_map (mx i).aemeasurable (heb i))
    exact he.mono fun ω hω => Finset.prod_congr rfl fun i hi => (hω i hi).symm
  · intro i hi
    exact (integral_nonneg fun ω => (hb i (Y i L ω)).1).trans (le_csSup (bb i) ⟨L,hl i hi,rfl⟩)
  · intro i hi
    let S (t : ProtectedQuery d → ℝ) := (fun l : ℝ≥0 => ∫ ω, t (Y i l ω) ∂μ) ''
      {l : ℝ≥0 | (l:ℝ) ∈ feasibleQueryRadii (D i) c}
    change sSup (S (b i)) ≤ sSup (S (f i))
    have ne : (S (b i)).Nonempty := ⟨_,L,hl i hi,rfl⟩
    have bd : BddAbove (S (f i)) := ⟨1,by rintro _ ⟨s,_,rfl⟩; exact bound i s⟩
    apply csSup_le ne
    rintro _ ⟨l,hl',rfl⟩
    exact (cmp i l).trans (le_csSup bd ⟨l,hl',rfl⟩)

end Capacity.Paper62
