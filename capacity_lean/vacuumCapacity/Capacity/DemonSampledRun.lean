import Capacity.IndependentNoiseRun
import Capacity.RecordPathLaw
import Capacity.DemonStepAgreement

/-! Explicit independent Poisson searches realize the sequential transition
law. Starting with an empty observed history gives the original demon's full
path law, and the stay policy gives the fresh greedy-cleaner path law. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω]

def initialObservation (e : E) (start : Space d) : E × Record d :=
  (e, (fun _ => 0, fun _ => start))

omit [MeasurableSpace Ω] in
theorem observation_zero (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (p : E × Ω) : observation config π start 0 p = initialObservation p.1 start := by
  simp [observation, observedRecord, observed, record, initialObservation]

def searchSample (config : Ω → Configuration d) (π : Policy d D E) (n k : ℕ)
    (p : (E × Record d) × Ω) : E × Record d := commonStep π (n + k) (p.1, config p.2)

theorem measurable_searchSample {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (n k : ℕ) :
    Measurable (searchSample config π n k) :=
  (measurable_commonStep π hD (n + k)).comp (measurable_fst.prodMk (hc.comp measurable_snd))

omit [MeasurableSpace Ω] in
theorem commonStepRun_eq_noiseRun (config : Ω → Configuration d) (π : Policy d D E)
    (n : ℕ) (o : E × Record d) (ω : ℕ → Ω) (k : ℕ) :
    commonStepRun π n o (fun j => config (ω j)) k = noiseRun (searchSample config π n) o ω k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [commonStepRun, noiseRun, searchSample, ih]

theorem measurable_commonStepRun_sample {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) (o : E × Record d) (k : ℕ) :
    Measurable (fun ω : ℕ → Ω => commonStepRun π n o (fun j => config (ω j)) k) := by
  simp_rw [commonStepRun_eq_noiseRun]
  exact measurable_noiseRun _ (measurable_searchSample hc π hD n) o k

theorem commonStepRun_coherent (π : Policy d D E) (n : ℕ) (o : E × Record d)
    (Q : ℕ → Configuration d) (k : ℕ) :
    observed (n + k) (commonStepRun π n o Q (k + 1)).2 =
      observed (n + k) (commonStepRun π n o Q k).2 :=
  congrArg Prod.snd (resampledStep_past π (n + k) (commonStepRun π n o Q k)
    (translateConfiguration ((commonStepRun π n o Q k).2.2 (n + k)) (Q k)))

def samplePath (config : Ω → Configuration d) (π : Policy d D E) (n : ℕ)
    (o : E × Record d) (ω : ℕ → Ω) : Path d :=
  fun k => (commonStepRun π n o (fun j => config (ω j)) k).2.2 (n + k)

theorem measurable_samplePath {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) (o : E × Record d) :
    Measurable (samplePath config π n o) :=
  measurable_pi_lambda _ (fun k =>
    ((measurable_pi_apply (n + k)).comp (measurable_snd.comp measurable_snd)).comp
      (measurable_commonStepRun_sample hc π hD n o k))

theorem measurable_samplePath_joint {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (fun p : (E × Record d) × (ℕ → Ω) => samplePath config π n p.1 p.2) := by
  apply measurable_pi_lambda
  intro k
  have hr : Measurable (fun p : (E × Record d) × (ℕ → Ω) =>
      commonStepRun π n p.1 (fun j => config (p.2 j)) k) := by
    simp_rw [commonStepRun_eq_noiseRun]
    exact measurable_noiseRun_joint _ (measurable_searchSample hc π hD n) k
  exact ((measurable_pi_apply (n + k)).comp (measurable_snd.comp measurable_snd)).comp hr

end Demon

theorem UnitPoissonCountLaw.demon_searchSample_kernel
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D) (n k : ℕ) :
    randomizedKernel μ (Demon.searchSample config π n k) (Demon.measurable_searchSample hc π hD n k) =
      Demon.stepKernel μ hc π hD (n + k) := by
  ext o : 1
  exact hProcess.demon_commonStep_law hc π hD (n + k) o

theorem UnitPoissonCountLaw.demon_sample_fresh_record_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (e : E) (start : Space d) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω =>
      Demon.commonStepRun π 0 (Demon.initialObservation e start) (fun j => config (ω j)) k) =
      ((Measure.dirac e).prod μ).map (Demon.observation config π start k) := by
  have hzero : Measure.dirac (Demon.initialObservation e start) =
      ((Measure.dirac e).prod μ).map (Demon.observation config π start 0) := by
    rw [Measure.dirac_prod, Measure.map_map (Demon.measurable_observation hc π hD start 0)
      measurable_prodMk_left]
    simp only [Function.comp_def, Demon.observation_zero]
    simp
  simp_rw [Demon.commonStepRun_eq_noiseRun]
  rw [noiseRun_marginal μ _ (Demon.measurable_searchSample hc π hD 0)]
  have heq : (fun j => randomizedKernel μ (Demon.searchSample config π 0 j)
      (Demon.measurable_searchSample hc π hD 0 j)) = fun j => Demon.stepKernel μ hc π hD (0 + j) := by
    funext j
    exact hProcess.demon_searchSample_kernel hc π hD 0 j
  rw [heq, hzero]
  simpa only [Nat.zero_add] using
    hProcess.demon_step_evolution_law hc hd (Measure.dirac e) π hD start 0 k

theorem UnitPoissonCountLaw.demon_sample_fresh_path_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (e : E) (start : Space d) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
      (Demon.samplePath config π 0 (Demon.initialObservation e start)) =
      ((Measure.dirac e).prod μ).map (fun p : E × Ω => Demon.path (config p.2).1 π p.1 start) := by
  apply Demon.observedPath_law_of_marginals (Measure.infinitePi (fun _ : ℕ => μ))
    ((Measure.dirac e).prod μ) 0
    (fun (ω : ℕ → Ω) k => Demon.commonStepRun π 0 (Demon.initialObservation e start) (fun j => config (ω j)) k)
    (fun k => Demon.observation config π start k)
    (fun p : E × Ω => Demon.path (config p.2).1 π p.1 start)
  · exact Demon.measurable_commonStepRun_sample hc π hD 0 _
  · exact Demon.measurable_observation hc π hD start
  · exact (Demon.measurable_path π hD start).comp ((hc.comp measurable_snd).prodMk measurable_fst)
  · exact hProcess.demon_sample_fresh_record_law hc hd π hD e start
  · exact Filter.Eventually.of_forall (fun ω k => Demon.commonStepRun_coherent π 0 _ _ k)
  · intro ω j k hjk
    change (Demon.observedRecord π ω.1 start k (config ω.2)).2 (0 + j) = _
    rw [Nat.zero_add]
    exact Demon.observedRecord_endpoint_le π ω.1 start (config ω.2) hjk

theorem UnitPoissonCountLaw.demon_sample_reference_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
      (Demon.samplePath config (Demon.stay D Unit) 0 (Demon.initialObservation () start)) =
      poissonGreedyLaw μ config start := by
  have hp : Measurable (fun p : Unit × Ω => Demon.path (config p.2).1 (Demon.stay D Unit) p.1 start) :=
    (Demon.measurable_path (Demon.stay D Unit) hD start).comp
      ((hc.comp measurable_snd).prodMk measurable_fst)
  rw [hProcess.demon_sample_fresh_path_law hc hd (Demon.stay D Unit) hD () start,
    Measure.dirac_prod, Measure.map_map hp measurable_prodMk_left]
  apply Measure.map_congr
  filter_upwards [hProcess.ae_infinite hd] with ω hω
  funext k
  exact (Demon.stay_eq_greedy (config ω).2 hω () start k).1

end Capacity
