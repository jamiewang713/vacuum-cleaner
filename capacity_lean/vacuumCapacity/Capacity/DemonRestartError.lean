import Capacity.DemonSelectedRestart
import Capacity.DemonHistoryTopology

/-! The conditional error of the actual Poisson restart coupling. The right
side is evaluated under the virgin cleaner law with the full observed history
held fixed. Both history returns and exit from the demon's domain are counted. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity
namespace Demon

def historyHitTest {d : ℕ} (n H : ℕ) : Set (Record d × Path d) :=
  {p | ∃ k : ℕ, 1 ≤ k ∧ k ≤ H ∧ p.1.2 n + p.2 k ∈ closure (history p.1 n)}

def domainExitTest {d : ℕ} (D : Set (Space d)) (n H : ℕ) :
    Set (Record d × Path d) :=
  {p | ∃ k < H, p.1.2 n + p.2 k ∉ D}

def couplingFailureTest {d : ℕ} (D : Set (Space d)) (n H : ℕ) :
    Set (Record d × Path d) :=
  historyHitTest n H ∪ domainExitTest D n H

theorem measurableSet_historyHitTest {d : ℕ} (n H : ℕ) :
    MeasurableSet (historyHitTest (d := d) n H) := by
  unfold historyHitTest
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have hu : Measurable (fun p : Record d × Path d => p.1.2 n + p.2 k) := by fun_prop
  have hm := (measurableSet_mem_closure_history n).preimage (measurable_fst.prodMk hu)
  by_cases hk : 1 ≤ k ∧ k ≤ H
  · simpa only [hk.1, hk.2, true_and, Set.preimage, mem_ofPred_eq] using hm
  · convert MeasurableSet.empty using 1
    ext p
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    tauto

theorem measurableSet_domainExitTest {d : ℕ} {D : Set (Space d)}
    (hD : MeasurableSet D) (n H : ℕ) :
    MeasurableSet (domainExitTest D n H) := by
  unfold domainExitTest
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k < H
  · have hu : Measurable (fun p : Record d × Path d => p.1.2 n + p.2 k) := by fun_prop
    simpa only [hk, true_and, Set.preimage, mem_compl_iff] using hD.compl.preimage hu
  · simp only [hk, false_and, ofPred_false]
    exact MeasurableSet.empty

theorem measurableSet_couplingFailureTest {d : ℕ} {D : Set (Space d)}
    (hD : MeasurableSet D) (n H : ℕ) :
    MeasurableSet (couplingFailureTest D n H) :=
  (measurableSet_historyHitTest n H).union (measurableSet_domainExitTest hD n H)

def freshSample {d : ℕ} {Ω E : Type*} [MeasurableSpace E] {D : Set (Space d)}
    (config : Ω → Configuration d) (π : Policy d D E) (start : Space d)
    (n : ℕ) (p : (E × Ω) × Ω) : Path d :=
  closedFreshPath π start n ((config p.1.2, p.1.1), config p.2)

theorem observation_add_increment {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    {D : Set (Space d)} (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (n : ℕ) (p : (E × Ω) × Ω) (k : ℕ) :
    (observation config π start n p.1).2.2 n + incrementSample config π start n p k =
      freshSample config π start n p k := by
  simp only [observation, observedRecord, observed_endpoint, incrementSample,
    restartIncrements, freshSample, path]
  abel

end Demon

theorem UnitPoissonCountLaw.demon_restart_test_identity
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ)
    {P : Set (E × Demon.Record d)} (hP : MeasurableSet P)
    {Q : Set (Demon.Record d × Path d)} (hQ : MeasurableSet Q) :
    ((ν.prod μ).prod μ) {p | Demon.observation config π start n p.1 ∈ P ∧
      ((Demon.observation config π start n p.1).2,
        Demon.incrementSample config π start n p) ∈ Q} =
      ∫⁻ p, P.indicator (fun o : E × Demon.Record d =>
        poissonGreedyLaw μ config 0 {b | (o.2, b) ∈ Q})
          (Demon.observation config π start n p) ∂ν.prod μ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (poissonGreedyLaw μ config 0) :=
    hProcess.greedyLaw_isProbabilityMeasure 0
  let M := ν.prod μ
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  let X := fun p : (E × Ω) × Ω => (o p.1, Demon.incrementSample config π start n p)
  have hX : Measurable X := (ho.comp measurable_fst).prodMk
    (Demon.measurable_incrementSample hc π hD start n)
  let A : Set ((E × Demon.Record d) × Path d) := {p | p.1 ∈ P ∧ (p.1.2, p.2) ∈ Q}
  have hA : MeasurableSet A := (hP.preimage measurable_fst).inter
    (hQ.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let K := fun z : E × Demon.Record d => poissonGreedyLaw μ config 0 {b | (z.2, b) ∈ Q}
  have hK : Measurable K :=
    (measurable_measure_prodMk_left hQ).comp measurable_snd
  have hinner (z : E × Demon.Record d) :
      poissonGreedyLaw μ config 0 {b | (z, b) ∈ A} = P.indicator K z := by
    by_cases hz : z ∈ P
    · simp only [A, mem_ofPred_eq, hz, true_and, indicator_of_mem hz, K]
    · simp [A, hz]
  have hlaw : (M.prod μ).map X = (M.map o).prod (poissonGreedyLaw μ config 0) :=
    hProcess.demon_restart_increments_joint_law hc hd ν π hD start n
  change (M.prod μ) (X ⁻¹' A) = _
  calc
    _ = ((M.prod μ).map X) A := (Measure.map_apply hX hA).symm
    _ = ((M.map o).prod (poissonGreedyLaw μ config 0)) A := by
      rw [hlaw]
    _ = ∫⁻ z, P.indicator K z ∂M.map o := by
      rw [Measure.prod_apply hA]
      exact lintegral_congr hinner
    _ = _ := lintegral_map (hK.indicator hP) ho

theorem UnitPoissonCountLaw.demon_restart_disagreement_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n H : ℕ)
    {P : Set (E × Demon.Record d)} (hP : MeasurableSet P) :
    ((ν.prod μ).prod μ) {p | Demon.observation config π start n p.1 ∈ P ∧
      ∃ k ≤ H, Demon.path (config p.1.2).1 π p.1.1 start (n + k) ≠
        Demon.freshSample config π start n p k} ≤
      ∫⁻ p, P.indicator (fun o : E × Demon.Record d =>
        poissonGreedyLaw μ config 0 {b | (o.2, b) ∈ Demon.couplingFailureTest D n H})
          (Demon.observation config π start n p) ∂ν.prod μ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hae := (Measure.quasiMeasurePreserving_fst (μ := ν.prod μ) (ν := μ)).ae
    (hProcess.demon_fill_continuation_ae hc hd ν π hD start)
  rw [← hProcess.demon_restart_test_identity hc hd ν π hD start n hP
    (Demon.measurableSet_couplingFailureTest hD n H)]
  apply measure_mono_ae
  filter_upwards [hae] with p hp
  intro hbad
  refine ⟨hbad.1, ?_⟩
  by_contra hnone
  have hh : Demon.history (Demon.observation config π start n p.1).2 n =
      Demon.swept (config p.1.2).1 π p.1.1 start n := Demon.history_observed n _
  have ha : ∀ k : ℕ, 1 ≤ k → k ≤ H →
      Demon.freshSample config π start n p k ∉
        closure (Demon.swept (config p.1.2).1 π p.1.1 start n) := by
    intro k hk hkH hmem
    apply hnone
    left
    refine ⟨k, hk, hkH, ?_⟩
    simpa only [Demon.observation_add_increment, hh] using hmem
  have hin : ∀ k < H, Demon.freshSample config π start n p k ∈ D := by
    intro k hk
    by_contra hout
    apply hnone
    right
    refine ⟨k, hk, ?_⟩
    simpa only [Demon.observation_add_increment] using hout
  obtain ⟨k, hk, hne⟩ := hbad.2
  exact hne (hp (config p.2) n H ha hin k hk)

 /-- A conditional coupling estimate on any event known at the restart time.
 The fresh-history failure bound is checked only on realized records in B. -/
theorem UnitPoissonCountLaw.demon_restart_disagreement_past_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n H : ℕ)
    {B : Set (E × Ω)} (hB : MeasurableSet[Demon.processInformation config π start n] B)
    {ε : ℝ≥0∞}
    (hε : ∀ p ∈ B, poissonGreedyLaw μ config 0
      {w | ((Demon.observation config π start n p).2, w) ∈
        Demon.couplingFailureTest D n H} ≤ ε) :
    ((ν.prod μ).prod μ) {p | p.1 ∈ B ∧
      ∃ k ≤ H, Demon.path (config p.1.2).1 π p.1.1 start (n + k) ≠
        Demon.freshSample config π start n p k} ≤ (ν.prod μ) B * ε := by
  obtain ⟨P, hP, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  apply (hProcess.demon_restart_disagreement_le hc hd ν π hD start n H hP).trans
  calc
    _ ≤ ∫⁻ p, (o ⁻¹' P).indicator (fun _ => ε) p ∂ν.prod μ := by
      apply lintegral_mono
      intro p
      change P.indicator (fun z : E × Demon.Record d =>
        poissonGreedyLaw μ config 0 {w | (z.2, w) ∈ Demon.couplingFailureTest D n H})
          (o p) ≤ (o ⁻¹' P).indicator (fun _ => ε) p
      by_cases hp : o p ∈ P
      · simpa only [indicator_of_mem hp, indicator_of_mem (show p ∈ o ⁻¹' P from hp)]
          using hε p hp
      · simp only [indicator_of_notMem hp,
          indicator_of_notMem (show p ∉ o ⁻¹' P from hp), le_refl]
    _ = _ := by rw [lintegral_indicator_const (hP.preimage ho), mul_comm]

end Capacity
