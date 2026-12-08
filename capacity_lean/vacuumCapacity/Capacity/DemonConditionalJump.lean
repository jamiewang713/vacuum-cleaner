import Capacity.DemonPoissonRestart
import Capacity.DemonHistoryTopology
import Capacity.FirstPoissonJump

/-! Exact conditional search-radius tails for the actual demon. The center
can be an arbitrary past-measurable exterior restart. All old swept balls
remain in the fresh-volume term. Teleportation distances are not search radii. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def freshSearchVolume (π : Policy d D E) (n : ℕ) (ρ : ℝ) (o : E × Record d) : ℝ :=
  (volume (ball (center π n o.1 o.2) ρ \ closure (history o.2 n))).toReal

theorem measurable_freshSearchVolume (π : Policy d D E) (hD : MeasurableSet D)
    (n : ℕ) (ρ : ℝ) : Measurable (freshSearchVolume π n ρ) := by
  have hb : MeasurableSet {p : (E × Record d) × Space d |
      p.2 ∈ ball (center π n p.1.1 p.1.2) ρ} :=
    measurableSet_lt (measurable_snd.dist ((measurable_center π hD n).comp measurable_fst))
      measurable_const
  have hh : MeasurableSet {p : (E × Record d) × Space d |
      p.2 ∈ closure (history p.1.2 n)} :=
    (measurableSet_mem_closure_history n).preimage
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_measure_prodMk_left (hb.diff hh)).ennreal_toReal

def searchRadius {Ω : Type*} (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (n : ℕ) (p : E × Ω) : ℝ :=
  dist (center π n p.1 (record (config p.2).1 π p.1 start n))
    (path (config p.2).1 π p.1 start (n + 1))

theorem measurable_searchRadius {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    Measurable (searchRadius config π start n) := by
  have hr := (measurable_record π hD start n).comp
    ((hc.comp measurable_snd).prodMk measurable_fst)
  exact ((measurable_center π hD n).comp (measurable_fst.prodMk hr)).dist
    (((measurable_pi_apply (n + 1)).comp (measurable_path π hD start)).comp
      ((hc.comp measurable_snd).prodMk measurable_fst))

theorem next_radius_iff_void {S : Set (Space d)}
    (hl : LocallyFiniteConfiguration S) (hi : S.Infinite)
    (π : Policy d D E) (n : ℕ) (e : E) (r : Record d) (ρ : ℝ) :
    ρ ≤ dist (center π n e r) (next S π n e r) ↔
      Disjoint S (ball (center π n e r) ρ \ history r n) := by
  have hinf := infinite_sdiff_of_locallyFinite hl hi (history_bounded r n)
  rw [next, nearestUnvisited_radius_iff_void (hl.mono sdiff_subset) hinf]
  simp only [Finset.coe_empty, sdiff_empty, Set.disjoint_left, mem_sdiff]
  tauto

theorem measurableSet_centerBallVoid (π : Policy d D E) (hD : MeasurableSet D)
    (n : ℕ) (ρ : ℝ) :
    MeasurableSet {p : (E × Record d) × Configuration d |
      Disjoint p.2.1 (ball (center π n p.1.1 p.1.2) ρ)} := by
  have h := measurableSet_forall_configuration measurable_snd
    (P := fun p : (E × Record d) × Configuration d =>
      fun x => ρ ≤ dist x (center π n p.1.1 p.1.2))
    (measurableSet_le measurable_const
      (measurable_snd.dist ((measurable_center π hD n).comp
        (measurable_fst.comp measurable_fst))))
  simpa only [Set.disjoint_left, mem_ball, not_lt] using h

end Demon

set_option maxHeartbeats 700000 in
/-- Event form of the exact conditional Poisson void law at a demon's search
center, including centers chosen outside the protected domain. -/
theorem UnitPoissonCountLaw.demon_conditional_search_tail
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) (ρ : ℝ) {P : Set (E × Demon.Record d)} (hP : MeasurableSet P) :
    (ν.prod μ) {p | Demon.observation config π start n p ∈ P ∧
      ρ ≤ Demon.searchRadius config π start n p} =
      ∫⁻ p, P.indicator (fun o => ENNReal.ofReal (Real.exp (-Demon.freshSearchVolume π n ρ o)))
        (Demon.observation config π start n p) ∂ν.prod μ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let M := ν.prod μ
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  let X := fun p : E × Ω => (o p, Demon.exteriorConfiguration n (o p).2 (config p.2))
  let Y := fun p : (E × Ω) × Ω => (o p.1, Demon.exteriorConfiguration n (o p.1).2 (config p.2))
  have hX : Measurable X := ho.prodMk
    ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp ho).prodMk (hc.comp measurable_snd)))
  have hY : Measurable Y := (ho.comp measurable_fst).prodMk
    ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp (ho.comp measurable_fst)).prodMk (hc.comp measurable_snd)))
  let A : Set ((E × Demon.Record d) × Configuration d) :=
    {q | q.1 ∈ P ∧ Disjoint q.2.1 (ball (Demon.center π n q.1.1 q.1.2) ρ)}
  have hA : MeasurableSet A := (hP.preimage measurable_fst).inter
    (Demon.measurableSet_centerBallVoid π hD n ρ)
  have hh (p : E × Ω) : Demon.history (o p).2 n =
      Demon.swept (config p.2).1 π p.1 start n := Demon.history_observed n _
  have hc' (p : E × Ω) : Demon.center π n (o p).1 (o p).2 =
      Demon.center π n p.1 (Demon.record (config p.2).1 π p.1 start n) := by
    simp only [o, Demon.observation, Demon.observedRecord, Demon.center_observed]
  have hi : ∀ᵐ p : E × Ω ∂M, (config p.2).1.Infinite :=
    Measure.quasiMeasurePreserving_snd.ae (hProcess.ae_infinite hd)
  have hevent : {p | o p ∈ P ∧ ρ ≤ Demon.searchRadius config π start n p} =ᵐ[M] X ⁻¹' A := by
    filter_upwards [hi, hProcess.demon_fresh_closed_configuration_eq_ae hc hd ν π hD start]
      with p hp hb
    apply propext
    change (o p ∈ P ∧ _) ↔ (o p ∈ P ∧ _)
    apply and_congr_right
    intro _
    rw [Demon.searchRadius, Demon.path_succ,
      Demon.next_radius_iff_void (config p.2).2 hp]
    change Disjoint (config p.2).1 (ball _ ρ \ Demon.swept (config p.2).1 π p.1 start n) ↔
      Disjoint ((config p.2).1 \ closure (Demon.history (o p).2 n))
        (ball (Demon.center π n (o p).1 (o p).2) ρ)
    rw [hh, hc', hb n]
    simp only [Set.disjoint_left, mem_sdiff]
    tauto
  have hinner (p : E × Ω) : μ {η | Y (p, η) ∈ A} =
      P.indicator (fun z => ENNReal.ofReal (Real.exp (-Demon.freshSearchVolume π n ρ z))) (o p) := by
    by_cases hp : o p ∈ P
    · rw [indicator_of_mem hp]
      let F := freshBallWindow (closure (Demon.history (o p).2 n))
        isClosed_closure.measurableSet (Demon.center π n (o p).1 (o p).2) ρ
      have hset : {η | Y (p, η) ∈ A} = {η | Disjoint (config η).1 F.1} := by
        ext η
        change (o p ∈ P ∧ Disjoint
          ((config η).1 ∩ (closure (Demon.history (o p).2 n))ᶜ)
            (ball (Demon.center π n (o p).1 (o p).2) ρ)) ↔ _
        simp only [hp, true_and, Set.disjoint_left, mem_inter_iff, mem_compl_iff,
          F, freshBallWindow, mem_sdiff]
        tauto
      rw [hset, hProcess.void_probability F]
      rfl
    · have hempty : {η | Y (p, η) ∈ A} = ∅ := by
        ext η
        change (o p ∈ P ∧ _) ↔ False
        simp only [hp, false_and]
      rw [hempty, measure_empty, indicator_of_notMem hp]
  calc
    _ = M (X ⁻¹' A) := measure_congr hevent
    _ = (M.map X) A := (Measure.map_apply hX hA).symm
    _ = ((M.prod μ).map Y) A := by
      rw [hProcess.demon_open_exterior_joint_law hc hd ν π hD start n]
    _ = (M.prod μ) (Y ⁻¹' A) := Measure.map_apply hY hA
    _ = ∫⁻ p, μ {η | Y (p, η) ∈ A} ∂M := Measure.prod_apply (hA.preimage hY)
    _ = _ := lintegral_congr hinner

end Capacity
