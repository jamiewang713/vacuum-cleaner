import Capacity.DemonSampledRun

/-! The sequential search coupling has an actual fresh reference path law.
Consequently its multi-search error is bounded by the fresh probability of
returning to the entire old swept history or leaving the demon's domain. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.sample_configurations_infinite_ae
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ k, (config (ω k)).1.Infinite := by
  rw [ae_all_iff]
  intro k
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).quasiMeasurePreserving.ae
    (hProcess.ae_infinite hd)

theorem UnitPoissonCountLaw.demon_sample_reference_increment_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun ω => fun k => Demon.samplePath config (Demon.stay D Unit) 0
        (Demon.initialObservation () start) ω k - start) = poissonGreedyLaw μ config 0 := by
  let V := Demon.samplePath config (Demon.stay D Unit) 0 (Demon.initialObservation () start)
  have hV : Measurable V := Demon.measurable_samplePath hc (Demon.stay D Unit) hD 0 _
  let center := fun v : Path d => fun k => v k - start
  have hcenter : Measurable center :=
    measurable_pi_lambda _ (fun k => (measurable_pi_apply k).sub measurable_const)
  calc
    _ = ((Measure.infinitePi (fun _ : ℕ => μ)).map V).map center :=
      (Measure.map_map hcenter hV).symm
    _ = (poissonGreedyLaw μ config start).map center := by
      rw [hProcess.demon_sample_reference_law hc hd hD start]
    _ = _ := by
      rw [poissonGreedyLaw, Measure.map_map hcenter (measurable_greedyPath hc measurable_const)]
      exact hProcess.centered_greedy_path_law hc start

namespace Demon

theorem samplePath_agrees_reference_of_not_failure
    {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (config : Ω → Configuration d) {D : Set (Space d)} (π : Policy d D E)
    (n : ℕ) (o : E × Record d) (ω : ℕ → Ω) (hi : ∀ k, (config (ω k)).1.Infinite)
    (H : ℕ)
    (hgood : (o.2, fun k => samplePath config (stay D Unit) 0
      (initialObservation () (o.2.2 n)) ω k - o.2.2 n) ∉ couplingFailureTest D n H) :
    ∀ k ≤ H, samplePath config π n o ω k =
      samplePath config (stay D Unit) 0 (initialObservation () (o.2.2 n)) ω k := by
  let V := samplePath config (stay D Unit) 0 (initialObservation () (o.2.2 n)) ω
  have hc (j : ℕ) : o.2.2 n + (V j - o.2.2 n) = V j := by abel
  have hh : history o.2 n = history o.2 n ∪
      history (initialObservation () (o.2.2 n)).2 0 := by
    change history o.2 n = history o.2 n ∪ {o.2.2 n}
    exact (union_eq_self_of_subset_right (singleton_subset_iff.mpr (history_current_mem o.2 n))).symm
  intro k hk
  have h := commonStepRun_agreement_of_avoids π n 0 o (initialObservation () (o.2.2 n))
    (fun j => config (ω j)) hi (history o.2 n) hh rfl k
    (fun j hj => by
      change V j ∈ D
      by_contra hout
      apply hgood
      right
      exact ⟨j, by omega, by change o.2.2 n + (V j - o.2.2 n) ∉ D; rwa [hc]⟩)
    (fun j hj hjk => by
      change V j ∉ closure (history o.2 n)
      intro hmem
      apply hgood
      left
      exact ⟨j, hj, by omega, by change o.2.2 n + (V j - o.2.2 n) ∈ _; rwa [hc]⟩)
  exact h.1

end Demon

/-- Unlike the static suffix construction, this error estimate uses a new
independent Poisson draw at each search, retaining the old history throughout. -/
theorem UnitPoissonCountLaw.demon_sample_disagreement_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (n : ℕ) (o : E × Demon.Record d) (H : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)) {ω | ∃ k ≤ H,
      Demon.samplePath config π n o ω k ≠
        Demon.samplePath config (Demon.stay D Unit) 0 (Demon.initialObservation () (o.2.2 n)) ω k} ≤
      poissonGreedyLaw μ config 0 {w | (o.2, w) ∈ Demon.couplingFailureTest D n H} := by
  let Z := fun ω => fun k => Demon.samplePath config (Demon.stay D Unit) 0
    (Demon.initialObservation () (o.2.2 n)) ω k - o.2.2 n
  have hV := Demon.measurable_samplePath hc (Demon.stay D Unit) hD 0
    (Demon.initialObservation () (o.2.2 n))
  have hZ : Measurable Z := measurable_pi_lambda _ (fun k =>
    ((measurable_pi_apply k).comp hV).sub measurable_const)
  let B : Set (Path d) := {w | (o.2, w) ∈ Demon.couplingFailureTest D n H}
  have hB : MeasurableSet B := (Demon.measurableSet_couplingFailureTest hD n H).preimage
    (measurable_const.prodMk measurable_id)
  calc
    _ ≤ (Measure.infinitePi (fun _ : ℕ => μ)) (Z ⁻¹' B) := by
      apply measure_mono_ae
      filter_upwards [hProcess.sample_configurations_infinite_ae hd] with ω hi
      intro hbad
      by_contra hgood
      obtain ⟨k, hk, hne⟩ := hbad
      exact hne (Demon.samplePath_agrees_reference_of_not_failure config π n o ω hi H hgood k hk)
    _ = ((Measure.infinitePi (fun _ : ℕ => μ)).map Z) B := (Measure.map_apply hZ hB).symm
    _ = _ := by rw [hProcess.demon_sample_reference_increment_law hc hd hD (o.2.2 n)]

end Capacity
