import Capacity.DemonPrefixDyadic

/-! Realize every deterministic split of the prefix coupling on one common
infinite search stream. This is the joint-law step needed for multiblock
concatenation; a collection of unrelated coupling witnesses would not suffice. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem noiseRun_tail_joint_law {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → A × Ω → A) (hf : ∀ n, Measurable (f n)) (a : A) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun ω => (noiseRun f a ω n, noiseTail n ω)) =
      ((Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω => noiseRun f a ω n)).prod
        (Measure.infinitePi (fun _ : ℕ => μ)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let F := fun z : Finset.range n → Ω => noiseRun f a (noisePrefixFill (Classical.ofNonempty : Ω) n z) n
  have hF : Measurable F := (measurable_noiseRun f hf a n).comp (measurable_noisePrefixFill _ n)
  have heq : F ∘ noisePrefix n = fun ω => noiseRun f a ω n := by
    funext ω
    apply noiseRun_congr
    intro k hk
    simp only [noisePrefixFill, noisePrefix, dif_pos hk]
  have hi := (noisePrefix_indep_tail μ n).comp hF measurable_id
  rw [heq] at hi
  rw [hi.map_prod_eq_prod_map_map (measurable_noiseRun f hf a n).aemeasurable
    (measurable_noiseTail n).aemeasurable, noiseTail_law]

namespace Demon

theorem completedSamplePath_restart {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (config : Ω → Configuration d) {D : Set (Space d)} (π : Policy d D E)
    (o : E × Record d) (ω : ℕ → Ω) (n : ℕ) :
    completedSamplePath config π n (commonStepRun π 0 o (fun j => config (ω j)) n)
      (noiseTail n ω) = samplePath config π 0 o ω := by
  funext k
  by_cases hk : k ≤ n
  · rw [completedSamplePath_prefix config π n _ _ hk]
    have h := coherent_records_coordinate 0
      (fun j => (commonStepRun π 0 o (fun j => config (ω j)) j).2)
      (fun j => commonStepRun_coherent π 0 o _ j) (a := k) (j := k) (k := n) (by omega) hk
    simpa only [samplePath, Nat.zero_add] using h.symm
  · have heq : n + (k - n) = k := Nat.add_sub_of_le (by omega)
    rw [← heq, completedSamplePath_suffix]
    simpa only [Nat.zero_add] using samplePath_restart config π 0 o ω n (k - n)

def streamSavedPair {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D : Set (Space d)) (start : Space d) (n : ℕ) (ω : ℕ → Ω) : CleanerSavedPair d :=
  (commonStepRun (stay D Unit) 0 (initialObservation () start) (fun j => config (ω j)) n,
    initialObservation () 0)

theorem measurable_streamSavedPair {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config) {D : Set (Space d)}
    (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    Measurable (streamSavedPair config D start n) :=
  (measurable_commonStepRun_sample hc (stay D Unit) hD 0 _ n).prodMk measurable_const

def streamPrefixPair {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D : Set (Space d)) (start : Space d) (n : ℕ) (ω : ℕ → Ω) : Path d × Path d :=
  (referenceSample config D (start, ω), referenceSample config D (0, noiseTail n ω))

theorem measurable_streamPrefixPair {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config) {D : Set (Space d)}
    (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    Measurable (streamPrefixPair config D start n) :=
  ((measurable_referenceSample hc hD).comp measurable_prodMk_left).prodMk
    ((measurable_referenceSample hc hD).comp (measurable_const.prodMk (measurable_noiseTail n)))

theorem cleanerPrefixSample_streamSavedPair {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (D : Set (Space d)) (start : Space d) (n : ℕ) (ω : ℕ → Ω) :
    cleanerPrefixSample config D n (streamSavedPair config D start n ω, noiseTail n ω) =
      streamPrefixPair config D start n ω := by
  apply Prod.ext
  · exact completedSamplePath_restart config (stay D Unit) (initialObservation () start) ω n
  · rfl

end Demon

theorem UnitPoissonCountLaw.demon_streamSavedPair_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (Demon.streamSavedPair config D start n) =
      Demon.cleanerSavedPairLaw μ config D start n := by
  let F := fun o : Unit × Demon.Record d => (o, Demon.initialObservation () (0 : Space d))
  have hF : Measurable F := measurable_id.prodMk measurable_const
  have hs := Demon.measurable_commonStepRun_sample hc (Demon.stay D Unit) hD 0
    (Demon.initialObservation () start) n
  change (Measure.infinitePi (fun _ : ℕ => μ)).map
    (F ∘ (fun ω => Demon.commonStepRun (Demon.stay D Unit) 0
      (Demon.initialObservation () start) (fun j => config (ω j)) n)) = _
  rw [← Measure.map_map hF hs, hProcess.demon_sample_fresh_record_law hc hd (Demon.stay D Unit) hD]
  rw [Measure.map_map hF (Demon.measurable_observation hc (Demon.stay D Unit) hD start n)]
  rfl

theorem UnitPoissonCountLaw.demon_streamSavedPair_tail_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun ω => (Demon.streamSavedPair config D start n ω, noiseTail n ω)) =
      (Demon.cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ)) := by
  let R := fun ω : ℕ → Ω => Demon.commonStepRun (Demon.stay D Unit) 0
    (Demon.initialObservation () start) (fun j => config (ω j)) n
  have hR : Measurable R := Demon.measurable_commonStepRun_sample hc (Demon.stay D Unit) hD 0 _ n
  let F := fun o : Unit × Demon.Record d => (o, Demon.initialObservation () (0 : Space d))
  have hF : Measurable F := measurable_id.prodMk measurable_const
  have hjoint : (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω => (R ω, noiseTail n ω)) =
      ((Measure.infinitePi (fun _ : ℕ => μ)).map R).prod (Measure.infinitePi (fun _ : ℕ => μ)) := by
    simp only [R, Demon.commonStepRun_eq_noiseRun]
    exact noiseRun_tail_joint_law μ _ (Demon.measurable_searchSample hc (Demon.stay D Unit) hD 0) _ n
  have hm : Measurable (fun ω => (R ω, noiseTail n ω)) := hR.prodMk (measurable_noiseTail n)
  change (Measure.infinitePi (fun _ : ℕ => μ)).map
    ((Prod.map F id) ∘ (fun ω => (R ω, noiseTail n ω))) = _
  rw [← Measure.map_map (hF.prodMap measurable_id) hm, hjoint,
    ← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id, Measure.map_map hF hR]
  change ((Measure.infinitePi (fun _ : ℕ => μ)).map (Demon.streamSavedPair config D start n)).prod _ = _
  rw [hProcess.demon_streamSavedPair_law hc hd hD start n]

theorem UnitPoissonCountLaw.demon_streamPrefixPair_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (Demon.streamPrefixPair config D start n) =
      Demon.cleanerPrefixCoupling μ config D start n := by
  have heq : Demon.streamPrefixPair config D start n =
      Demon.cleanerPrefixSample config D n ∘
        (fun ω => (Demon.streamSavedPair config D start n ω, noiseTail n ω)) := by
    funext ω
    exact (Demon.cleanerPrefixSample_streamSavedPair config D start n ω).symm
  rw [heq, ← Measure.map_map (Demon.measurable_cleanerPrefixSample hc hD n)
    ((Demon.measurable_streamSavedPair hc hD start n).prodMk (measurable_noiseTail n)),
    hProcess.demon_streamSavedPair_tail_law hc hd hD start n]
  rfl

end Capacity
