import Paper62.ProtectedLastQueryProduct

/-! Proposition 3.1 through the first completed global query, with
an independently randomized initial action, the paper's exterior
cutoff rule, and arbitrary Borel events of the projected records. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

def feasibleQueryRadii {d : ℕ} (D : Set (Space d)) (c : Space d) : Set ℝ :=
  {r | 0 ≤ r ∧ (c ∈ D → ∃ w ∉ D, dist c w = r)}

theorem measurableSet_feasibleQueryRadii {d : ℕ} {D : Set (Space d)} (hD : IsOpen D)
    (c : Space d) : MeasurableSet (feasibleQueryRadii D c) := by
  by_cases hc : c ∈ D
  · have he : feasibleQueryRadii D c = Ici 0 ∩ ⋃ n : ℕ, dist c '' (closedBall c (n:ℝ) ∩ Dᶜ) := by
      ext r
      constructor
      · intro h
        obtain ⟨w,hw,hr⟩ := h.2 hc
        exact ⟨h.1,mem_iUnion.mpr ⟨⌈dist w c⌉₊,w,⟨mem_closedBall.mpr (Nat.le_ceil _),hw⟩,hr⟩⟩
      · rintro ⟨hp,hu⟩
        obtain ⟨_,w,hw,hr⟩ := mem_iUnion.mp hu
        exact ⟨hp,fun _ => ⟨w,hw.2,hr⟩⟩
    rw [he]
    exact measurableSet_Ici.inter (MeasurableSet.iUnion fun n =>
      (((isCompact_closedBall c (n:ℝ)).inter_right hD.isClosed_compl).image
        (continuous_const.dist continuous_id)).isClosed.measurableSet)
  · have he : feasibleQueryRadii D c = Ici 0 := by ext; simp [feasibleQueryRadii,hc]
    rw [he]
    exact measurableSet_Ici

/-- The optimal probability for one local query, over its initial
center and every cutoff allowed from that center. -/
def oneQueryValue {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cfg : Ω → Configuration d) (D : Set (Space d)) (B : Set (ProtectedQuery d)) : ℝ :=
  sSup ((fun a : Space d × ℝ≥0 =>
    μ.real {ω | queryRecord a.1 a.2 (protectedSearch D a.1 a.2 (cfg ω)) ∈ B}) ''
    {a : Space d × ℝ≥0 | (a.2:ℝ) ∈ feasibleQueryRadii D a.1})

private theorem action_le_oneQueryValue {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (cfg : Ω → Configuration d) (D : Set (Space d)) (B : Set (ProtectedQuery d))
    (c : Space d) (L : ℝ≥0) (hl : (L:ℝ) ∈ feasibleQueryRadii D c) :
    μ.real {ω | queryRecord c L (protectedSearch D c L (cfg ω)) ∈ B} ≤ oneQueryValue μ cfg D B :=
  le_csSup ⟨1,by rintro _ ⟨a,_,rfl⟩; exact measureReal_le_one⟩ ⟨(c,L),hl,rfl⟩

private theorem oneQuery_product_at_action {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (I : Finset ι) (D : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i))
    (hb : ∀ i, Bornology.IsBounded (D i)) (hdj : (I : Set ι).PairwiseDisjoint D)
    (B : ι → Set (ProtectedQuery d)) (hB : ∀ i, MeasurableSet (B i)) (c : Space d) (L : ℝ≥0)
    (hL : (L:ℝ) ∈ feasibleQueryRadii (⋃ j ∈ I, D j) c) :
    μ.real {ω | ∀ i ∈ I, (queryRecord c L (protectedSearch (⋃ j ∈ I, D j) c L (cfg ω))).project
      (D i) ∈ B i} ≤ ∏ i ∈ I, oneQueryValue μ cfg (D i) (B i) := by
  let := hp.isProbabilityMeasure
  let A (i : ι) := {w : Space d | queryRecord c 0 (.inl w) ∈ B i}
  let H (i : ι) := {r : ℝ | queryRecord c r.toNNReal (.inr ()) ∈ B i}
  let K (i : ι) := feasibleQueryRadii (D i) c
  have mA (i : ι) : MeasurableSet (A i) :=
    (hB i).preimage (ProtectedQuery.measurable_record measurable_const measurable_const measurable_inl)
  have mH (i : ι) : MeasurableSet (H i) := (hB i).preimage
    (ProtectedQuery.measurable_record measurable_const measurable_real_toNNReal measurable_const)
  have hl (i : ι) (hi : i ∈ I) : (L:ℝ) ∈ K i := by
    refine ⟨L.2,fun hci => ?_⟩
    obtain ⟨w,hw,hr⟩ := hL.2 (mem_iUnion₂.mpr ⟨i,hi,hci⟩)
    exact ⟨w,fun h => hw (mem_iUnion₂.mpr ⟨i,hi,h⟩),hr⟩
  have hh := protected_last_query_product hp hc hd I D (fun i => (hD i).measurableSet) hb hdj c L A mA H K mH
    (fun i => measurableSet_feasibleQueryRadii (hD i) c) (fun _ _ hr => hr.1) hl
    (fun i hi j hj w hw => ⟨dist_nonneg,fun _ => ⟨w,
      Set.disjoint_left.mp (hdj hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) hw,rfl⟩⟩)
  let v (i : ι) (l : ℝ≥0) := μ.real {ω | protectedSearch (D i) c l (cfg ω) ∈ acceptsLastQuery (A i) (H i) l}
  have hv (i : ι) (l : ℝ≥0) : v i l = μ.real {ω | queryRecord c l (protectedSearch (D i) c l (cfg ω)) ∈ B i} := by
    apply congrArg μ.real
    ext ω
    cases he : protectedSearch (D i) c l (cfg ω) <;> simp [A,H,acceptsLastQuery,he,queryRecord]
  have hbd (i : ι) : BddAbove ((v i) '' {l : ℝ≥0 | (l:ℝ) ∈ K i}) :=
    ⟨1,by rintro _ ⟨l,_,rfl⟩; exact measureReal_le_one⟩
  apply le_trans _ (le_trans hh (Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)))
  · refine measureReal_mono ?_ (measure_ne_top μ _)
    intro ω hw i hi
    have hr := hw i hi
    cases he : protectedSearch (⋃ j ∈ I, D j) c L (cfg ω) with
    | inr u => simpa [he,A,H,ProtectedQuery.project,ProtectedQuery.outcome,acceptsLastQuery,queryRecord] using hr
    | inl w =>
      have ht : (dist c w).toNNReal = nndist c w := by
        apply NNReal.eq
        exact Real.coe_toNNReal _ dist_nonneg
      by_cases hwi : w ∈ D i <;>
        simpa [he,A,H,ProtectedQuery.project,ProtectedQuery.outcome,acceptsLastQuery,queryRecord,hwi,ht] using hr
  · exact (show 0 ≤ v i L from measureReal_nonneg).trans (le_csSup (hbd i) ⟨L,hl i hi,rfl⟩)
  · change sSup ((v i) '' {l : ℝ≥0 | (l:ℝ) ∈ K i}) ≤ _
    have hs : ((v i) '' {l : ℝ≥0 | (l:ℝ) ∈ K i}).Nonempty := ⟨v i L,L,hl i hi,rfl⟩
    apply csSup_le hs
    rintro _ ⟨l,hl,rfl⟩
    change v i l ≤ _
    rw [hv]
    exact action_le_oneQueryValue cfg _ _ c l hl

private theorem probability_le_of_section_bound {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (E × Ω)} (ms : MeasurableSet S) {v : ℝ} (hv : ∀ e, μ.real (Prod.mk e ⁻¹' S) ≤ v) :
    (ν.prod μ).real S ≤ v := by
  obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure ν
  apply ENNReal.toReal_le_of_le_ofReal (measureReal_nonneg.trans (hv e))
  rw [Measure.prod_apply ms]
  calc
    _ ≤ ∫⁻ _ : E, ENNReal.ofReal v ∂ν := lintegral_mono fun x => by
      simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (hv x)
    _ = _ := by simp

/-- Proposition 3.1 at horizon one. The controller may draw the
initial center and cutoff jointly from any independent seed. -/
theorem protected_one_query_product {d : ℕ} {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [DecidableEq ι] {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (hc : Measurable cfg) (hd : 0 < d) (I : Finset ι) (D : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i))
    (hb : ∀ i, Bornology.IsBounded (D i)) (hdj : (I : Set ι).PairwiseDisjoint D)
    (B : ι → Set (ProtectedQuery d)) (hB : ∀ i, MeasurableSet (B i))
    (ν : Measure E) [IsProbabilityMeasure ν] (a : E → Space d × ℝ≥0) (ma : Measurable a)
    (ha : ∀ e, ((a e).2:ℝ) ∈ feasibleQueryRadii (⋃ j ∈ I, D j) (a e).1) :
    let O (p : E × Ω) := protectedSearch (⋃ j ∈ I, D j) (a p.1).1 (a p.1).2 (cfg p.2)
    (ν.prod μ).real {p | ∀ i ∈ I, (queryRecord (a p.1).1 (a p.1).2 (O p)).project (D i) ∈ B i} ≤
      ∏ i ∈ I, oneQueryValue μ cfg (D i) (B i) := by
  intro O
  let := hp.isProbabilityMeasure
  let S := {p : E × Ω | ∀ i ∈ I, (queryRecord (a p.1).1 (a p.1).2 (O p)).project (D i) ∈ B i}
  have ma' : Measurable (fun p : E × Ω => a p.1) := ma.comp measurable_fst
  have mo : Measurable O := measurable_protectedSearch (U := fun _ => ⋃ j ∈ I, D j)
    (hc.comp measurable_snd) ((I.measurableSet_biUnion (fun i _ => (hD i).measurableSet)).preimage measurable_snd)
    ma'.fst ma'.snd
  have ms : MeasurableSet S := by
    simp only [S,ofPred_forall]
    exact I.measurableSet_biInter fun i _ => (hB i).preimage
      ((ProtectedQuery.measurable_project (hD i).measurableSet).comp (ProtectedQuery.measurable_record ma'.fst ma'.snd mo))
  refine probability_le_of_section_bound μ ν ms (fun e => ?_)
  exact oneQuery_product_at_action hp hc hd I D hD hb hdj B hB (a e).1 (a e).2 (ha e)

end Capacity.Paper62
