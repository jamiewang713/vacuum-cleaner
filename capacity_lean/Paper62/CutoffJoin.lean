import Paper62.CutoffJoinTrial

/-! The full cutoff walk and its fresh suffix on the same indexed innovations. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*}
local notation "Stream" => ℕ → Ω × sphere (0 : Space d) 1

/-- The state at absolute time `t` of a fresh walk started from zero at
absolute time `b`. Its first query uses innovation number `b`. -/
def cutoffBlockState (a : ℝ) (config : Ω → Configuration d) (b : ℕ) (w : Stream) (t : ℕ) :=
  sampledCutoffRun a config (0,∅) (noiseTail b w) (t-b)

def cutoffJoin (a : ℝ) (config : Ω → Configuration d) (start left right : ℕ) (w : Stream) : Space d :=
  (cutoffBlockState a config start w (start+left+right)).1 -
    (cutoffBlockState a config start w (start+left)).1 -
    (cutoffBlockState a config (start+left) w (start+left+right)).1

def cutoffBlockSparse (a H : ℝ) (config : Ω → Configuration d) (b t : ℕ) (w : Stream) : Prop :=
  sparsePositions a H (fun i => (sampledCutoffRun a config (0,∅) (noiseTail b w) i).1) (t-b)

theorem cutoffBlockState_congr (a : ℝ) (config : Ω → Configuration d) (b t : ℕ) {w v : Stream}
    (h : ∀ i < t, w i = v i) : cutoffBlockState a config b w t = cutoffBlockState a config b v t :=
  cutoffRun_congr a _ (fun j hj => congrArg (fun x : Ω × sphere (0 : Space d) 1 => config x.1)
    (h (b+j) (by omega))) (fun j hj => congrArg Prod.snd (h (b+j) (by omega)))

theorem cutoffBlockState_measurable [MeasurableSpace Ω] (a : ℝ) {config : Ω → Configuration d}
    (hc : Measurable config) (b t : ℕ) : Measurable (fun w => (cutoffBlockState a config b w t).1) :=
  (sampledCutoffRun_tip_measurable a hc (0,∅) MeasurableSet.empty (t-b)).comp (measurable_noiseTail b)

theorem cutoffBlockSparse_measurable [MeasurableSpace Ω] (a H : ℝ) {config : Ω → Configuration d}
    (hc : Measurable config) (b t : ℕ) : MeasurableSet {w | cutoffBlockSparse a H config b t w} :=
  (isClosed_sparsePositions a H (t-b)).measurableSet.preimage (measurable_pi_lambda _ (fun i =>
    (sampledCutoffRun_tip_measurable a hc (0,∅) MeasurableSet.empty i).comp (measurable_noiseTail b)))

theorem sparsePositions_mono {a H : ℝ} {W : Path d} {i j : ℕ} (h : sparsePositions a H W j)
    (hij : i ≤ j) : sparsePositions a H W i := by
  intro x u hu
  apply (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_mono (Nat.succ_le_succ hij))))).trans (h x u hu)

theorem cutoffBlockSparse_congr (a H : ℝ) (config : Ω → Configuration d) {b t : ℕ} (hb : b ≤ t)
    {w v : Stream} (h : ∀ i < t, w i = v i) :
    cutoffBlockSparse a H config b t w ↔ cutoffBlockSparse a H config b t v := by
  let Y := sampledCutoffRun a config (0,∅)
  have he (j : ℕ) (hj : j ≤ t-b) : Y (noiseTail b w) j = Y (noiseTail b v) j :=
    cutoffRun_congr a _ (fun i hi => congrArg (fun x : Ω × sphere (0 : Space d) 1 => config x.1)
      (h (b+i) (by omega))) (fun i hi => congrArg Prod.snd (h (b+i) (by omega)))
  have hf (x : Space d) (u : ℝ) : (Finset.range ((t-b)+1)).filter
      (fun i => dist (Y (noiseTail b w) i).1 x < u*a) = (Finset.range ((t-b)+1)).filter
      (fun i => dist (Y (noiseTail b v) i).1 x < u*a) := by
    apply Finset.filter_congr
    intro i hi
    rw [he i (by have := Finset.mem_range.mp hi; omega)]
  unfold cutoffBlockSparse sparsePositions
  simp only [Y] at hf
  simp only [hf]

theorem cutoffBlockState_splice (a : ℝ) (config : Ω → Configuration d) {b t : ℕ} (hb : b ≤ t)
    (w v : Stream) (j : ℕ) :
    cutoffBlockState a config b (spliceStream t (noisePrefix t w) v) (t+j) =
      sampledCutoffRun a config (cutoffBlockState a config b w t) v j := by
  let w' := spliceStream t (noisePrefix t w) v
  have he : cutoffBlockState a config b w' t = cutoffBlockState a config b w t :=
    cutoffBlockState_congr a config b t (fun i hi => by simp [w',spliceStream,hi,noisePrefix])
  have htail : noiseTail (t-b) (noiseTail b w') = v := by
    funext k
    change spliceStream t _ v (b+(t-b+k)) = v k
    rw [show b+(t-b+k) = t+k by omega]
    simp [spliceStream]
  change sampledCutoffRun a config (0,∅) (noiseTail b w') (t+j-b) = _
  rw [show t+j-b = (t-b)+j by omega,sampledCutoffRun_restart,htail]
  exact congrArg (fun s => sampledCutoffRun a config s v j) he

/-- The relative increments ending at the absolute time `t` disagree. -/
def cutoffMismatch (a : ℝ) (config : Ω → Configuration d) (b t : ℕ) (w : Stream) : Prop :=
  (cutoffBlockState a config 0 w t).1 - (cutoffBlockState a config 0 w (t-1)).1 ≠
    (cutoffBlockState a config b w t).1 - (cutoffBlockState a config b w (t-1)).1

private def sparseMismatch (a H : ℝ) (config : Ω → Configuration d) (b t : ℕ) : Set Stream :=
  {w | b < t ∧ cutoffMismatch a config b t w ∧
    cutoffBlockSparse a H config 0 t w ∧ cutoffBlockSparse a H config b t w}

private theorem sparseMismatch_measurable [MeasurableSpace Ω] (a H : ℝ) {config : Ω → Configuration d}
    (hc : Measurable config) (b t : ℕ) : MeasurableSet (sparseMismatch a H config b t) := by
  have hb : MeasurableSet { _w : Stream | b < t } := by by_cases h : b < t <;> simp [h]
  apply MeasurableSet.inter hb
  apply MeasurableSet.inter _ ((cutoffBlockSparse_measurable a H hc 0 t).inter (cutoffBlockSparse_measurable a H hc b t))
  exact (measurableSet_eq_fun ((cutoffBlockState_measurable a hc 0 t).sub (cutoffBlockState_measurable a hc 0 (t-1)))
    ((cutoffBlockState_measurable a hc b t).sub (cutoffBlockState_measurable a hc b (t-1)))).compl

private theorem sparseMismatch_adapted [MeasurableSpace Ω] (a H : ℝ) {config : Ω → Configuration d}
    (hc : Measurable config) (b t : ℕ) (defaultSample : Ω × sphere (0 : Space d) 1) :
    MeasurableSet[MeasurableSpace.comap (noisePrefix t) inferInstance] (sparseMismatch a H config b t) := by
  let V := sparseMismatch a H config b t
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨noisePrefixFill defaultSample t ⁻¹' V,
    (sparseMismatch_measurable a H hc b t).preimage (measurable_noisePrefixFill _ _),?_⟩
  ext w
  let v := noisePrefixFill defaultSample t (noisePrefix t w)
  have he (i : ℕ) (hi : i < t) : v i = w i := by simp [v,noisePrefixFill,noisePrefix,hi]
  change (b < t ∧ cutoffMismatch a config b t v ∧ _ ∧ _) ↔ _
  by_cases hb : b < t
  · have hm : cutoffMismatch a config b t v ↔ cutoffMismatch a config b t w := by
      unfold cutoffMismatch
      have he' (i : ℕ) (hi : i < t-1) := he i (by omega)
      rw [cutoffBlockState_congr a config 0 t he,cutoffBlockState_congr a config b t he,
        cutoffBlockState_congr a config 0 (t-1) he',cutoffBlockState_congr a config b (t-1) he']
    exact and_congr_right' (and_congr hm (and_congr (cutoffBlockSparse_congr a H config (Nat.zero_le t) he)
      (cutoffBlockSparse_congr a H config hb.le he)))
  · change (_ ∧ _) ↔ (b < t ∧ _)
    simp [hb]

/-- Count every mismatch for which both histories are still sparse. The
next trial starts with the entire prefix revealed through that mismatch. -/
theorem cutoff_join_mismatch_count [MeasurableSpace Ω] (hd : 0 < d) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hc : Measurable config) (a H : ℝ) (b m k : ℕ) :
    let π := cutoffInnovationLaw hd μ
    (∀ s z, SparseCutoffState a H s → SparseCutoffState a H z → ∀ j < m,
      π {v | ∃ i < j, cutoffIncrement a config s v i ≠ cutoffIncrement a config z v i} ≤ 1/4) →
    π {w | k < ((Finset.Icc 1 m).filter (fun i => b < i ∧ cutoffMismatch a config b i w ∧
      cutoffBlockSparse a H config 0 i w ∧ cutoffBlockSparse a H config b i w)).card} ≤ (1/4 : ℝ≥0∞)^k := by
  intro π hpair
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => ν)))
  let V := sparseMismatch a H config b
  let F (t : ℕ) := MeasurableSpace.comap (noisePrefix (Ω := Ω × sphere (0 : Space d) 1) t) inferInstance
  obtain ⟨c,_⟩ := nonempty_of_measure_ne_zero (μ := ν) (s := univ) (by simp [ν])
  have htrial (t : ℕ) (ht : t ≤ m) (B : Set Stream) (hB : MeasurableSet[F t] B)
      (hBV : B ⊆ {w | 0 < t ∧ w ∈ V t}) :
      π (B ∩ ⋃ i ∈ Finset.Icc (t+1) m, V i) ≤ (1/4 : ℝ≥0∞)*π B := by
    apply noisePrefix_trial_le ν t hB (Finset.measurableSet_biUnion _ (fun i _ => sparseMismatch_measurable a H hc b i))
    intro w hw
    obtain ⟨ht₀,hbt,_,hs,hz⟩ := hBV hw
    let st (r : ℕ) := cutoffBlockState a config r w t
    have hreal (r : ℕ) (hr : cutoffBlockSparse a H config r t w) : SparseCutoffState a H (st r) :=
      ⟨0,_,_,t-r,rfl,hr⟩
    apply (measure_mono _).trans (hpair (st 0) (st b) (hreal 0 hs) (hreal b hz) (m-t) (by omega))
    intro v hv
    obtain ⟨i,hi,_,hmis,_,_⟩ := mem_iUnion₂.mp hv
    obtain ⟨hit,him⟩ := Finset.mem_Icc.mp hi
    let j := i-t-1
    refine ⟨j,by dsimp [j]; omega,?_⟩
    let w' := spliceStream t (noisePrefix t w) v
    have hinc (r : ℕ) (hr : r ≤ t) :
        (cutoffBlockState a config r w' i).1 - (cutoffBlockState a config r w' (i-1)).1 =
        cutoffIncrement a config (st r) v j := by
      have h₁ := cutoffBlockState_splice a config hr w v (j+1)
      have h₀ := cutoffBlockState_splice a config hr w v j
      rw [show t+(j+1) = i by dsimp [j]; omega] at h₁
      rw [show t+j = i-1 by dsimp [j]; omega] at h₀
      unfold cutoffIncrement; rw [← h₁,← h₀]
    exact fun he => hmis ((hinc 0 (Nat.zero_le _)).trans (he.trans (hinc b hbt.le).symm))
  apply (measure_mono _).trans (separatedVisit_geometric π F noisePrefix_monotone
    (fun i => (measurable_noisePrefix i).comap_le) (fun i => sparseMismatch_adapted a H hc b i c) 1 m _ htrial k)
  intro w hw
  by_contra hn
  have h := card_visits_le_of_no_separatedVisit V (by decide : 0 < 1) w m k
    (fun i hi hs => hn (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),hs⟩))
  have he : (Finset.Icc 1 m).filter (fun i => w ∈ V i) = (Finset.Icc 1 m).filter
      (fun i => b < i ∧ cutoffMismatch a config b i w ∧
        cutoffBlockSparse a H config 0 i w ∧ cutoffBlockSparse a H config b i w) :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [he,mul_one] at h
  exact h.not_gt hw

end Capacity.Paper62
