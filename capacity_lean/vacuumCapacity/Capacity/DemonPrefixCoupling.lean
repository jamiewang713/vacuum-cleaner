import Capacity.DemonSampledPrefix
import Capacity.DemonConcatenationBound

/-! The shared search stream yields a prefix-preserving cleaner coupling.
The original full path and an independent fresh suffix live on the SAME
sample space used by the stopping-time discrepancy estimate. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

abbrev CleanerSavedPair (d : ℕ) := (Unit × Record d) × (Unit × Record d)

def cleanerSavedPair {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D : Set (Space d)) (start : Space d) (n : ℕ) (p : Unit × Ω) : CleanerSavedPair d :=
  (observation config (stay D Unit) start n p, initialObservation () 0)

theorem measurable_cleanerSavedPair {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config) {D : Set (Space d)}
    (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    Measurable (cleanerSavedPair config D start n) :=
  (measurable_observation hc (stay D Unit) hD start n).prodMk measurable_const

def cleanerSavedPairLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (D : Set (Space d)) (start : Space d) (n : ℕ) :
    Measure (CleanerSavedPair d) :=
  ((Measure.dirac ()).prod μ).map (cleanerSavedPair config D start n)

theorem cleanerSavedPairLaw_probability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hc : Measurable config) {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    IsProbabilityMeasure (cleanerSavedPairLaw μ config D start n) :=
  Measure.isProbabilityMeasure_map (measurable_cleanerSavedPair hc hD start n).aemeasurable

theorem cleanerSavedPairLaw_fst {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {config : Ω → Configuration d} (hc : Measurable config)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    (cleanerSavedPairLaw μ config D start n).map Prod.fst =
      ((Measure.dirac ()).prod μ).map (observation config (stay D Unit) start n) := by
  rw [cleanerSavedPairLaw, Measure.map_map measurable_fst (measurable_cleanerSavedPair hc hD start n)]
  rfl

theorem cleanerSavedPairLaw_snd_ae {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {config : Ω → Configuration d} (hc : Measurable config)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    ∀ᵐ o ∂cleanerSavedPairLaw μ config D start n, o.2 = initialObservation () 0 := by
  apply (ae_map_iff (measurable_cleanerSavedPair hc hD start n).aemeasurable
    (measurableSet_eq_fun measurable_snd measurable_const)).mpr
  exact Filter.Eventually.of_forall (fun _ => rfl)

def cleanerPrefixSample {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D : Set (Space d)) (n : ℕ) (p : PairSample d Unit Unit Ω) : Path d × Path d :=
  (completedSamplePath config (stay D Unit) n p.1.1 p.2,
    referenceSample config D (0, p.2))

theorem measurable_cleanerPrefixSample {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config)
    {D : Set (Space d)} (hD : MeasurableSet D) (n : ℕ) :
    Measurable (cleanerPrefixSample config D n) :=
  ((measurable_completedSamplePath hc (stay D Unit) hD n).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      ((measurable_referenceSample hc hD).comp (measurable_const.prodMk measurable_snd))

def cleanerPrefixCoupling {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (D : Set (Space d)) (start : Space d) (n : ℕ) :
    Measure (Path d × Path d) :=
  ((cleanerSavedPairLaw μ config D start n).prod (Measure.infinitePi (fun _ : ℕ => μ))).map
    (cleanerPrefixSample config D n)

end Demon

theorem UnitPoissonCountLaw.demon_stay_path_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) :
    ((Measure.dirac ()).prod μ).map
      (fun p : Unit × Ω => Demon.path (config p.2).1 (Demon.stay D Unit) p.1 start) =
      poissonGreedyLaw μ config start :=
  (hProcess.demon_sample_fresh_path_law hc hd (Demon.stay D Unit) hD () start).symm.trans
    (hProcess.demon_sample_reference_law hc hd hD start)

theorem UnitPoissonCountLaw.demon_prefix_sample_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n : ℕ)
    (σ : Measure (Demon.CleanerSavedPair d)) [IsProbabilityMeasure σ]
    (hσ : σ.map Prod.fst = ((Measure.dirac ()).prod μ).map
      (Demon.observation config (Demon.stay D Unit) start n)) :
    PrefixConcatenationLaw (poissonGreedyLaw μ config) start n
      ((σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map (Demon.cleanerPrefixSample config D n)) := by
  have : IsProbabilityMeasure (poissonGreedyLaw μ config 0) := hProcess.greedyLaw_isProbabilityMeasure 0
  let M := σ.prod (Measure.infinitePi (fun _ : ℕ => μ))
  let f := Demon.cleanerPrefixSample config D n
  have hf : Measurable f := Demon.measurable_cleanerPrefixSample hc hD n
  have hactual : (M.map f).map Prod.fst = poissonGreedyLaw μ config start := by
    rw [Measure.map_map measurable_fst hf]
    exact (hProcess.demon_completed_sample_path_law hc hd (Measure.dirac ())
      (Demon.stay D Unit) hD start n σ measurable_fst hσ).trans
        (hProcess.demon_stay_path_law hc hd hD start)
  refine ⟨Measure.isProbabilityMeasure_map hf.aemeasurable, hactual, ?_⟩
  let v := fun o : Demon.CleanerSavedPair d => freezePath n o.1.2.2
  have hv : Measurable v := (measurable_freezePath n).comp
    (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hp : Measurable (fun p : Path d × Path d => (freezePath n p.1, p.2)) :=
    ((measurable_freezePath n).comp measurable_fst).prodMk measurable_snd
  have hr : Measurable (fun p : Demon.PairSample d Unit Unit Ω =>
      (p.1, Demon.referenceSample config D (0, p.2))) :=
    measurable_fst.prodMk ((Demon.measurable_referenceSample hc hD).comp
      (measurable_const.prodMk measurable_snd))
  have hprod : M.map (fun p => (p.1, Demon.referenceSample config D (0, p.2))) =
      σ.prod (poissonGreedyLaw μ config 0) := by
    have h := hProcess.demon_sample_reference_product_law hc hd hD σ
      (show Measurable (fun _ : Demon.CleanerSavedPair d => (0 : Space d)) from measurable_const)
    change M.map (fun p => (p.1, Demon.referenceIncrementSample config D (0, p.2))) = _ at h
    have hzero (ω : ℕ → Ω) : Demon.referenceIncrementSample config D (0, ω) =
        Demon.referenceSample config D (0, ω) := by
      funext k
      exact sub_zero _
    simpa only [hzero] using h
  have hfirst : σ.map v = (poissonGreedyLaw μ config start).map (freezePath n) := by
    rw [← hactual, Measure.map_map (measurable_freezePath n) measurable_fst,
      Measure.map_map ((measurable_freezePath n).comp measurable_fst) hf]
    have heq : (fun p => freezePath n (f p).1) = v ∘ Prod.fst := by
      funext p
      exact Demon.freezePath_completedSamplePath config (Demon.stay D Unit) n p.1.1 p.2
    change σ.map v = M.map (fun p => freezePath n (f p).1)
    rw [heq, ← Measure.map_map hv measurable_fst]
    simp only [M, Measure.map_fst_prod, measure_univ, one_smul]
  change (M.map f).map _ = _
  rw [Measure.map_map hp hf]
  have heq : (fun p => (freezePath n (f p).1, (f p).2)) =
      (Prod.map v id) ∘ (fun p => (p.1, Demon.referenceSample config D (0, p.2))) := by
    funext p
    apply Prod.ext
    · exact Demon.freezePath_completedSamplePath config (Demon.stay D Unit) n p.1.1 p.2
    · rfl
  change M.map (fun p => (freezePath n (f p).1, (f p).2)) = _
  rw [heq, ← Measure.map_map (hv.prodMap measurable_id) hr, hprod,
    ← Measure.map_prod_map _ _ hv measurable_id, Measure.map_id, hfirst]

theorem UnitPoissonCountLaw.demon_cleanerPrefixCoupling_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    PrefixConcatenationLaw (poissonGreedyLaw μ config) start n
      (Demon.cleanerPrefixCoupling μ config D start n) := by
  let := Demon.cleanerSavedPairLaw_probability μ hc hD start n
  exact hProcess.demon_prefix_sample_law hc hd hD start n _
    (Demon.cleanerSavedPairLaw_fst μ hc hD start n)

end Capacity
