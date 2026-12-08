import Capacity.ConfigurationInformation
import Mathlib.MeasureTheory.Constructions.Projective

/-! The original finite-window Poisson count specification determines probabilities of all
measurable configuration events. Overlapping windows are handled by disjoint refinement;
no stationarity or uniqueness premise is added. -/

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace Capacity

def reconstructWindowCounts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Finset ι → ℕ) : ι → ℕ := fun i => ∑ s : Finset ι, if i ∈ s then x s else 0

theorem measurable_reconstructWindowCounts {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (reconstructWindowCounts (ι := ι)) := by
  unfold reconstructWindowCounts
  fun_prop

def poissonCountVectorLaw {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → PoissonWindow d) : Measure (ι → ℕ) :=
  (Measure.pi (fun s : Finset ι => poissonMeasure (poissonWindowRate (windowAtom E s)))).map
    reconstructWindowCounts

theorem poissonCountVectorLaw_isProbabilityMeasure {d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (E : ι → PoissonWindow d) :
    IsProbabilityMeasure (poissonCountVectorLaw E) :=
  Measure.isProbabilityMeasure_map measurable_reconstructWindowCounts.aemeasurable

theorem UnitPoissonCountLaw.countVector_hasLaw {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (E : ι → PoissonWindow d) :
    HasLaw (fun ω i => configurationCount (E i) (config ω)) (poissonCountVectorLaw E) μ := by
  have hatoms := (hProcess.independent_counts_fintype (windowAtom E)
    (windowAtom_pairwise_disjoint E)).hasLaw_pi (fun s => hProcess.count_law (windowAtom E s))
  have hrec : HasLaw reconstructWindowCounts (poissonCountVectorLaw E)
      (Measure.pi (fun s : Finset ι => poissonMeasure (poissonWindowRate (windowAtom E s)))) :=
    ⟨measurable_reconstructWindowCounts.aemeasurable, rfl⟩
  have heq : reconstructWindowCounts ∘ (fun ω s => configurationCount (windowAtom E s) (config ω)) =
      (fun ω i => configurationCount (E i) (config ω)) := by
    funext ω i
    exact (configurationCount_eq_sum_atoms E i (config ω)).symm
  simpa only [heq] using hrec.comp hatoms

def configurationCountProcess {d : ℕ} (q : Configuration d) : PoissonWindow d → ℕ :=
  fun E => configurationCount E q

theorem measurable_configurationCountProcess {d : ℕ} :
    Measurable (configurationCountProcess (d := d)) :=
  measurable_pi_lambda _ (fun E => measurable_configurationCount E)

theorem configurationMeasurableSpace_eq_comap {d : ℕ} :
    configurationMeasurableSpace d =
      MeasurableSpace.comap (configurationCountProcess (d := d)) inferInstance := by
  exact (MeasurableSpace.comap_process_pi (fun E q => configurationCount E q)).symm

theorem UnitPoissonCountLaw.configuration_map_eq_of_measurable
    {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {config : Ω → Configuration d} {config' : Ω' → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hProcess' : UnitPoissonCountLaw ν config')
    (hm : Measurable config) (hm' : Measurable config') : μ.map config = ν.map config' := by
  classical
  let P := fun s : Finset (PoissonWindow d) => poissonCountVectorLaw (fun E : s => E.1)
  let (s : Finset (PoissonWindow d)) : IsProbabilityMeasure (P s) :=
    poissonCountVectorLaw_isProbabilityMeasure _
  have hproj : IsProjectiveLimit ((μ.map config).map configurationCountProcess) P := by
    intro s
    have hs : Measurable (s.restrict : (PoissonWindow d → ℕ) → (s → ℕ)) :=
      measurable_pi_lambda _ (fun E : s => measurable_pi_apply E.1)
    rw [Measure.map_map hs measurable_configurationCountProcess]
    rw [Measure.map_map (hs.comp measurable_configurationCountProcess) hm]
    exact (hProcess.countVector_hasLaw (fun E : s => E.1)).map_eq
  have hproj' : IsProjectiveLimit ((ν.map config').map configurationCountProcess) P := by
    intro s
    have hs : Measurable (s.restrict : (PoissonWindow d → ℕ) → (s → ℕ)) :=
      measurable_pi_lambda _ (fun E : s => measurable_pi_apply E.1)
    rw [Measure.map_map hs measurable_configurationCountProcess]
    rw [Measure.map_map (hs.comp measurable_configurationCountProcess) hm']
    exact (hProcess'.countVector_hasLaw (fun E : s => E.1)).map_eq
  have hcount := hproj.unique hproj'
  apply Measure.ext
  intro B hB
  change MeasurableSet[configurationMeasurableSpace d] B at hB
  rw [configurationMeasurableSpace_eq_comap] at hB
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  rw [← Measure.map_apply measurable_configurationCountProcess hD, hcount,
    Measure.map_apply measurable_configurationCountProcess hD]

theorem UnitPoissonCountLaw.completion {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config) :
    @UnitPoissonCountLaw d (NullMeasurableSpace Ω μ) inferInstance μ.completion config := by
  refine ⟨fun E => ?_, fun n E hE => hProcess.independent_counts n E hE⟩
  have hm : Measurable (fun ω : NullMeasurableSpace Ω μ => configurationCount E (config ω)) :=
    (hProcess.count_law E).aemeasurable.nullMeasurable.measurable'
  refine ⟨hm.aemeasurable, ?_⟩
  apply Measure.ext
  intro B hB
  calc
    _ = μ.completion {ω : NullMeasurableSpace Ω μ | configurationCount E (config ω) ∈ B} :=
      Measure.map_apply hm hB
    _ = μ {ω | configurationCount E (config ω) ∈ B} := rfl
    _ = _ := (hProcess.count_law E).measure_eq hB

theorem UnitPoissonCountLaw.configuration_event_probability_eq
    {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {config : Ω → Configuration d} {config' : Ω' → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hProcess' : UnitPoissonCountLaw ν config')
    {B : Set (Configuration d)} (hB : MeasurableSet B) :
    μ (config ⁻¹' B) = ν (config' ⁻¹' B) := by
  have heq := @UnitPoissonCountLaw.configuration_map_eq_of_measurable d
    (NullMeasurableSpace Ω μ) (NullMeasurableSpace Ω' ν) _ _ μ.completion ν.completion
    config config' hProcess.completion hProcess'.completion
    hProcess.configuration_measurable_completion hProcess'.configuration_measurable_completion
  calc
    _ = (μ.completion.map (fun ω : NullMeasurableSpace Ω μ => config ω)) B :=
      (Measure.map_apply hProcess.configuration_measurable_completion hB).symm
    _ = (ν.completion.map (fun ω : NullMeasurableSpace Ω' ν => config' ω)) B :=
      congrArg (fun m : Measure (Configuration d) => m B) heq
    _ = _ := Measure.map_apply hProcess'.configuration_measurable_completion hB

end Capacity
