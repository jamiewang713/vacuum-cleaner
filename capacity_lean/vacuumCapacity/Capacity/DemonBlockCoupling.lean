import Capacity.DemonIndependentBlocks
import Capacity.BlockConcatenation

/-! The actual cleaner and independent finite fresh blocks on one probability
space. The two-block error bounds are those of cleanerPrefixCoupling, not
unrelated existence witnesses. Geometric estimates remain explicit inputs. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace Capacity

structure BlockConcatenationLaw {d : ℕ} (law : Parameters.FreshLaw d)
    (start : Space d) (cut : ℕ → ℕ) (γ : Measure (Path d × (ℕ → Path d))) : Prop where
  probability : IsProbabilityMeasure γ
  actual_law : γ.map Prod.fst = law start
  blocks_law : γ.map Prod.snd = Measure.infinitePi
    (fun i : ℕ => (law 0).map (freezePath (noiseWindowLength cut i)))

def blockDiscrepancy {d : ℕ} (start : Space d) (cut : ℕ → ℕ) (K : ℕ) (b : ℝ) :
    Set (Path d × (ℕ → Path d)) :=
  {p | ∃ t ≤ cut K, b < dist (p.1 t) (blockJoin start cut p.2 K t)}

theorem measurableSet_blockDiscrepancy {d : ℕ} (start : Space d) (cut : ℕ → ℕ) (K : ℕ) (b : ℝ) :
    MeasurableSet (blockDiscrepancy start cut K b) := by
  unfold blockDiscrepancy
  simp only [Set.ofPred_exists, Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro t
  exact MeasurableSet.inter (by simp) (measurableSet_lt measurable_const
    (((measurable_pi_apply t).comp measurable_fst).dist
      ((measurable_pi_apply t).comp ((measurable_blockJoin start cut K).comp measurable_snd))))

namespace Demon

def cleanerBlockSample {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D : Set (Space d)) (start : Space d) (cut : ℕ → ℕ) (ω : ℕ → Ω) : Path d × (ℕ → Path d) :=
  (referenceSample config D (start, ω), fun i => freshStreamBlock config D cut i ω)

theorem measurable_cleanerBlockSample {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config) {D : Set (Space d)}
    (hD : MeasurableSet D) (start : Space d) (cut : ℕ → ℕ) :
    Measurable (cleanerBlockSample config D start cut) :=
  ((measurable_referenceSample hc hD).comp measurable_prodMk_left).prodMk
    (measurable_pi_lambda _ (fun i => measurable_freshStreamBlock hc hD cut i))

def cleanerBlockCoupling {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (D : Set (Space d))
    (start : Space d) (cut : ℕ → ℕ) : Measure (Path d × (ℕ → Path d)) :=
  (Measure.infinitePi (fun _ : ℕ => μ)).map (cleanerBlockSample config D start cut)

theorem freshStreamBlock_zero {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D : Set (Space d)) (cut : ℕ → ℕ) (i : ℕ) (ω : ℕ → Ω) :
    freshStreamBlock config D cut i ω 0 = 0 := rfl

theorem stream_block_discrepancy_imp {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (D : Set (Space d)) (start : Space d)
    {cut : ℕ → ℕ} (hcut : Monotone cut) {i K : ℕ} (hi : i < K)
    {b : ℝ} (hb : 0 ≤ b) (ω : ℕ → Ω)
    (hbad : ∃ s ≤ noiseWindowLength cut i,
      b < dist (referenceSample config D (start, ω) (cut i + s))
        (referenceSample config D (start, ω) (cut i) + freshStreamBlock config D cut i ω s)) :
    streamPrefixPair config D start (cut i) ω ∈ prefixDiscrepancy (cut i) (cut K) (fun _ => b) := by
  obtain ⟨s, hs, he⟩ := hbad
  have hspos : 1 ≤ s := by
    by_contra h
    have : s = 0 := by omega
    subst s
    simp only [freshStreamBlock_zero, add_zero, dist_self] at he
    exact (not_lt_of_ge hb) he
  have ht : cut i + s ≤ cut K := by
    have hinc := hcut (show i + 1 ≤ K by omega)
    have hiinc := hcut (show i ≤ i + 1 by omega)
    dsimp [noiseWindowLength] at hs
    omega
  refine ⟨cut i + s, ht, ?_⟩
  rw [prefixJoin_eq_suffix (cut i) _ hspos]
  simpa only [streamPrefixPair, freshStreamBlock, freezePath, min_eq_left hs] using he

theorem referenceSample_eq_start_add {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (D : Set (Space d)) (start : Space d) (ω : ℕ → Ω) (k : ℕ) :
    referenceSample config D (start, ω) k = start + referenceSample config D (0, ω) k := by
  have h := congrFun (referenceIncrementSample_eq config D D start 0 ω) k
  change referenceSample config D (start, ω) k - start = referenceSample config D (0, ω) k - 0 at h
  rw [sub_zero] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end Demon

theorem Demon.prefixJoin_streamPrefixPair_zero {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (D : Set (Space d)) (start : Space d) (ω : ℕ → Ω) :
    prefixJoin 0 (Demon.streamPrefixPair config D start 0 ω) =
      Demon.referenceSample config D (start, ω) := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
      simp only [prefixJoin, if_neg (show ¬ k + 1 ≤ 0 by omega), Nat.sub_zero]
      have htail : noiseTail 0 ω = ω := by funext j; simp [noiseTail]
      change start + Demon.referenceSample config D (0, noiseTail 0 ω) (k + 1) = _
      rw [htail]
      exact (Demon.referenceSample_eq_start_add config D start ω (k + 1)).symm

theorem UnitPoissonCountLaw.demon_cleanerPrefixCoupling_zero_error
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (H : ℕ)
    {b : ℝ} (hb : 0 ≤ b) :
    Demon.cleanerPrefixCoupling μ config D start 0 (prefixDiscrepancy 0 H (fun _ => b)) = 0 := by
  rw [← hProcess.demon_streamPrefixPair_law hc hd hD start 0,
    Measure.map_apply (Demon.measurable_streamPrefixPair hc hD start 0)
      (measurableSet_prefixDiscrepancy 0 H _)]
  have heq : Demon.streamPrefixPair config D start 0 ⁻¹' prefixDiscrepancy 0 H (fun _ => b) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨k, _, he⟩
    rw [Demon.prefixJoin_streamPrefixPair_zero] at he
    change b < dist (Demon.referenceSample config D (start, ω) k)
      (Demon.referenceSample config D (start, ω) k) at he
    rw [dist_self] at he
    exact (not_lt_of_ge hb) he
  rw [heq, measure_empty]

theorem UnitPoissonCountLaw.demon_cleanerBlockCoupling_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d)
    {cut : ℕ → ℕ} (hcut : Monotone cut) :
    BlockConcatenationLaw (poissonGreedyLaw μ config) start cut
      (Demon.cleanerBlockCoupling μ config D start cut) := by
  have hf := Demon.measurable_cleanerBlockSample hc hD start cut
  refine ⟨Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_⟩
  · rw [Demon.cleanerBlockCoupling, Measure.map_map measurable_fst hf]
    exact hProcess.demon_sample_reference_law hc hd hD start
  · rw [Demon.cleanerBlockCoupling, Measure.map_map measurable_snd hf]
    exact hProcess.demon_freshStreamBlocks_joint_law hc hd hD hcut

theorem UnitPoissonCountLaw.demon_cleanerBlockCoupling_error_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d)
    {cut : ℕ → ℕ} (hcut : Monotone cut) (hzero : cut 0 = 0)
    (K : ℕ) (δ : ℕ → ℝ) (hδ : ∀ i < K, 0 ≤ δ i) (ε : ℕ → ℝ≥0∞)
    (hbound : ∀ i < K, Demon.cleanerPrefixCoupling μ config D start (cut i)
      (prefixDiscrepancy (cut i) (cut K) (fun _ => δ i)) ≤ ε i) :
    Demon.cleanerBlockCoupling μ config D start cut
      (blockDiscrepancy start cut K (∑ i ∈ Finset.range K, δ i)) ≤
        ∑ i ∈ Finset.range K, ε i := by
  rw [Demon.cleanerBlockCoupling, Measure.map_apply (Demon.measurable_cleanerBlockSample hc hD start cut)
    (measurableSet_blockDiscrepancy start cut K _)]
  apply blockJoin_error_probability_le (Measure.infinitePi (fun _ : ℕ => μ))
    (fun ω => Demon.referenceSample config D (start, ω))
    (fun ω i => Demon.freshStreamBlock config D cut i ω) start hcut hzero
    (fun _ => rfl) (fun ω i => Demon.freshStreamBlock_zero config D cut i ω) K δ hδ ε
  intro i hi
  apply (measure_mono (Demon.stream_block_discrepancy_imp config D start hcut hi (hδ i hi))).trans
  have h := hbound i hi
  rw [← hProcess.demon_streamPrefixPair_law hc hd hD start (cut i),
    Measure.map_apply (Demon.measurable_streamPrefixPair hc hD start (cut i))
      (measurableSet_prefixDiscrepancy (cut i) (cut K) _)] at h
  exact h

end Capacity
