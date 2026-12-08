import Capacity.DemonStreamPrefix
import Capacity.NoiseWindows

/-! Fresh blocks cut from the shared search stream are mutually independent
as finite paths. The infinite suffixes overlap; only each block up to its
prescribed length is used in this independence statement. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

theorem samplePath_congr_noise {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (config : Ω → Configuration d) {D : Set (Space d)} (π : Policy d D E)
    (n : ℕ) (o : E × Record d) (m : ℕ) {ω ω' : ℕ → Ω}
    (h : ∀ k < m, ω k = ω' k) :
    freezePath m (samplePath config π n o ω) = freezePath m (samplePath config π n o ω') := by
  funext k
  unfold freezePath samplePath
  simp only [commonStepRun_eq_noiseRun]
  rw [noiseRun_congr (searchSample config π n) o (min k m)
    (fun j hj => h j (hj.trans_le (min_le_right k m)))]

def freshStreamBlock {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D : Set (Space d)) (cut : ℕ → ℕ) (i : ℕ) (ω : ℕ → Ω) : Path d :=
  freezePath (noiseWindowLength cut i) (referenceSample config D (0, noiseTail (cut i) ω))

theorem measurable_freshStreamBlock {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config) {D : Set (Space d)}
    (hD : MeasurableSet D) (cut : ℕ → ℕ) (i : ℕ) :
    Measurable (freshStreamBlock config D cut i) :=
  (measurable_freezePath _).comp ((measurable_referenceSample hc hD).comp
    (measurable_const.prodMk (measurable_noiseTail (cut i))))

theorem freshStreamBlock_from_window {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (D : Set (Space d)) (cut : ℕ → ℕ)
    (default : Ω) (i : ℕ) (ω : ℕ → Ω) :
    freezePath (noiseWindowLength cut i) (referenceSample config D
      (0, noisePrefixFill default (noiseWindowLength cut i) (noiseWindows cut ω i))) =
      freshStreamBlock config D cut i ω := by
  apply samplePath_congr_noise
  intro k hk
  simp only [noisePrefixFill, dif_pos hk, noiseWindows, noiseTail]

end Demon

theorem UnitPoissonCountLaw.demon_frozen_reference_window_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (default : Ω) (m : ℕ) :
    (Measure.infinitePi (fun _ : Finset.range m => μ)).map
      (fun z => freezePath m (Demon.referenceSample config D (0, noisePrefixFill default m z))) =
      (poissonGreedyLaw μ config 0).map (freezePath m) := by
  have hF : Measurable (fun z => freezePath m
      (Demon.referenceSample config D (0, noisePrefixFill default m z))) :=
    (measurable_freezePath m).comp ((Demon.measurable_referenceSample hc hD).comp
      (measurable_const.prodMk (measurable_noisePrefixFill default m)))
  rw [← noisePrefix_law μ m, Measure.map_map hF (measurable_noisePrefix m)]
  have heq : (fun ω => freezePath m (Demon.referenceSample config D
      (0, noisePrefixFill default m (noisePrefix m ω)))) =
      fun ω => freezePath m (Demon.referenceSample config D (0, ω)) := by
    funext ω
    apply Demon.samplePath_congr_noise
    intro k hk
    simp only [noisePrefixFill, dif_pos hk, noisePrefix]
  change (Measure.infinitePi (fun _ : ℕ => μ)).map
    (fun ω => freezePath m (Demon.referenceSample config D (0, noisePrefixFill default m (noisePrefix m ω)))) = _
  have href : Measurable (fun ω : ℕ → Ω => Demon.referenceSample config D (0, ω)) :=
    (Demon.measurable_referenceSample hc hD).comp measurable_prodMk_left
  rw [heq]
  calc
    _ = ((Measure.infinitePi (fun _ : ℕ => μ)).map
        (fun ω => Demon.referenceSample config D (0, ω))).map (freezePath m) :=
      (Measure.map_map (measurable_freezePath m) href).symm
    _ = _ := by
      change ((Measure.infinitePi (fun _ : ℕ => μ)).map
        (Demon.samplePath config (Demon.stay D Unit) 0 (Demon.initialObservation () 0))).map _ = _
      rw [hProcess.demon_sample_reference_law hc hd hD]

theorem UnitPoissonCountLaw.demon_freshStreamBlocks_joint_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) {cut : ℕ → ℕ} (hcut : Monotone cut) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω i => Demon.freshStreamBlock config D cut i ω) =
      Measure.infinitePi (fun i : ℕ => (poissonGreedyLaw μ config 0).map
        (freezePath (noiseWindowLength cut i))) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let default : Ω := Classical.ofNonempty
  let F := fun i => fun z : Finset.range (noiseWindowLength cut i) → Ω =>
    freezePath (noiseWindowLength cut i) (Demon.referenceSample config D
      (0, noisePrefixFill default (noiseWindowLength cut i) z))
  have hF (i : ℕ) : Measurable (F i) :=
    (measurable_freezePath _).comp ((Demon.measurable_referenceSample hc hD).comp
      (measurable_const.prodMk (measurable_noisePrefixFill default _)))
  have heq : (fun ω i => Demon.freshStreamBlock config D cut i ω) =
      (fun z i => F i (z i)) ∘ noiseWindows cut := by
    funext ω i
    exact (Demon.freshStreamBlock_from_window config D cut default i ω).symm
  have hmap : Measurable (fun z : (i : ℕ) → Finset.range (noiseWindowLength cut i) → Ω =>
      fun i => F i (z i)) := measurable_pi_lambda _ (fun i => (hF i).comp (measurable_pi_apply i))
  rw [heq, ← Measure.map_map hmap
    (measurable_noiseWindows cut), noiseWindows_joint_law μ hcut, Measure.infinitePi_map_pi _ hF]
  congr 1
  funext i
  exact hProcess.demon_frozen_reference_window_law hc hd hD default (noiseWindowLength cut i)

end Capacity
