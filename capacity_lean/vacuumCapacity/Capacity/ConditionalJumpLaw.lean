import Capacity.PoissonFillIn
import Capacity.FirstPoissonJump

/-! The exact next-jump tail conditional on the explored prefix. This is a
transition law derived from the original Poisson model, not a hypothesis
about access or coupling. The volume is the actual unexplored part of the
ball at the current endpoint. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

/-- Use an independent full Poisson configuration to sample the next point
outside the history. This deterministic sampling map includes the tie rule. -/
def prefixNextPoint {d : ℕ} (n : ℕ) (p : Path d × Configuration d) : Space d :=
  greedyPath (pathExteriorConfiguration n p.1 p.2).1 (p.1 n) 1

theorem measurable_prefixNextPoint {d : ℕ} (n : ℕ) :
    Measurable (prefixNextPoint (d := d) n) := by
  have hu : Measurable (fun p : Path d × Configuration d => p.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  exact measurable_greedyPath_eval (measurable_pathExteriorConfiguration n) hu 1

set_option maxHeartbeats 600000 in
/-- The actual next point has exactly the law of the independent-Poisson
sampling map, jointly with the entire prefix. This supplies the one-step
transition required for a construction driven by independent randomness. -/
theorem UnitPoissonCountLaw.next_point_joint_law_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    μ.map (fun ω => (greedyPrefix start n (config ω),
      greedyPath (config ω).1 start (n + 1))) =
      (μ.prod μ).map (fun p : Ω × Ω => (greedyPrefix start n (config p.1),
        prefixNextPoint n (greedyPrefix start n (config p.1), config p.2))) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let v := fun ω => greedyPrefix start n (config ω)
  have hv : Measurable v := (measurable_greedyPrefix start n).comp hc
  let X := fun ω => (v ω, pathExteriorConfiguration n (v ω) (config ω))
  let Y := fun p : Ω × Ω => (v p.1, pathExteriorConfiguration n (v p.1) (config p.2))
  have hX : Measurable X := hv.prodMk
    ((measurable_pathExteriorConfiguration n).comp (hv.prodMk hc))
  have hY : Measurable Y := (hv.comp measurable_fst).prodMk
    ((measurable_pathExteriorConfiguration n).comp
      ((hv.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  let f := fun q : Path d × Configuration d => (q.1, greedyPath q.2.1 (q.1 n) 1)
  have hu : Measurable (fun q : Path d × Configuration d => q.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_greedyPath_eval measurable_snd hu 1)
  have hh (ω : Ω) : pathHistory (v ω) n = sweptHistory (config ω).1 start n :=
    (pathHistory_frozen (greedyPath (config ω).1 start) n).trans
      (pathHistory_greedyPath (config ω).1 start n)
  have hactual : (fun ω => (v ω, greedyPath (config ω).1 start (n + 1))) =ᵐ[μ] f ∘ X := by
    filter_upwards [hProcess.ae_infinite hd,
      hProcess.fresh_closed_configuration_eq_ae hd start] with ω hi hclosed
    apply Prod.ext
    · rfl
    change greedyPath (config ω).1 start (n + 1) =
      greedyPath ((config ω).1 \ closure (pathHistory (v ω) n)) (v ω n) 1
    rw [hh, hclosed n]
    have hend : v ω n = greedyPath (config ω).1 start n := by
      simp only [v, greedyPrefix, min_self]
    rw [hend, greedyPath_restart_outside_history (config ω).2 hi]
  calc
    _ = μ.map (f ∘ X) := Measure.map_congr hactual
    _ = (μ.map X).map f := (Measure.map_map hf hX).symm
    _ = ((μ.prod μ).map Y).map f := by
      rw [hProcess.open_exterior_joint_law_of_measurable hc hd start n]
    _ = _ := Measure.map_map hf hY

theorem UnitPoissonCountLaw.next_point_joint_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
      (greedyPrefix start n (config ω), greedyPath (config ω).1 start (n + 1))) =
      (μ.completion.prod μ.completion).map
        (fun p : NullMeasurableSpace Ω μ × NullMeasurableSpace Ω μ =>
          (greedyPrefix start n (config p.1),
            prefixNextPoint n (greedyPrefix start n (config p.1), config p.2))) :=
  hProcess.completion.next_point_joint_law_of_measurable
    hProcess.configuration_measurable_completion hd start n

def freshJumpVolume {d : ℕ} (n : ℕ) (ρ : ℝ) (v : Path d) : ℝ :=
  (volume (ball (v n) ρ \ closure (pathHistory v n))).toReal

theorem measurableSet_prefixBallVoid {d : ℕ} (n : ℕ) (ρ : ℝ) :
    MeasurableSet {p : Path d × Configuration d | Disjoint p.2.1 (ball (p.1 n) ρ)} := by
  have h := measurableSet_forall_configuration measurable_snd
    (P := fun p : Path d × Configuration d => fun x => ρ ≤ dist x (p.1 n))
    (measurableSet_le measurable_const
      (measurable_snd.dist ((measurable_pi_apply n).comp
        (measurable_fst.comp measurable_fst))))
  simpa only [Set.disjoint_left, mem_ball, not_lt] using h

set_option maxHeartbeats 700000 in
/-- Event form of P(J_n >= rho | prefix) = exp(-fresh volume). It holds
against every measurable prefix event, with no relaxation assumption. -/
theorem UnitPoissonCountLaw.conditional_jump_tail_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) (ρ : ℝ) {P : Set (Path d)} (hP : MeasurableSet P) :
    μ {ω | greedyPrefix start n (config ω) ∈ P ∧
      ρ ≤ dist (greedyPath (config ω).1 start n) (greedyPath (config ω).1 start (n + 1))} =
      ∫⁻ ω, P.indicator (fun v => ENNReal.ofReal (Real.exp (-freshJumpVolume n ρ v)))
        (greedyPrefix start n (config ω)) ∂μ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let v := fun ω => greedyPrefix start n (config ω)
  have hv : Measurable v := (measurable_greedyPrefix start n).comp hc
  let X := fun ω => (v ω, pathExteriorConfiguration n (v ω) (config ω))
  let Y := fun p : Ω × Ω => (v p.1, pathExteriorConfiguration n (v p.1) (config p.2))
  have hX : Measurable X := hv.prodMk
    ((measurable_pathExteriorConfiguration n).comp (hv.prodMk hc))
  have hY : Measurable Y := (hv.comp measurable_fst).prodMk
    ((measurable_pathExteriorConfiguration n).comp
      ((hv.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  let D : Set (Path d × Configuration d) :=
    {p | p.1 ∈ P ∧ Disjoint p.2.1 (ball (p.1 n) ρ)}
  have hD : MeasurableSet D := (hP.preimage measurable_fst).inter
    (measurableSet_prefixBallVoid n ρ)
  have hh (ω : Ω) : pathHistory (v ω) n = sweptHistory (config ω).1 start n :=
    (pathHistory_frozen (greedyPath (config ω).1 start) n).trans
      (pathHistory_greedyPath (config ω).1 start n)
  have hend (ω : Ω) : v ω n = greedyPath (config ω).1 start n := by
    simp only [v, greedyPrefix, min_self]
  have hevent : {ω | v ω ∈ P ∧
      ρ ≤ dist (greedyPath (config ω).1 start n) (greedyPath (config ω).1 start (n + 1))}
        =ᵐ[μ] X ⁻¹' D := by
    filter_upwards [hProcess.ae_infinite hd,
      hProcess.fresh_closed_configuration_eq_ae hd start] with ω hi hclosed
    apply propext
    change (v ω ∈ P ∧ _) ↔ (v ω ∈ P ∧ _)
    apply and_congr_right
    intro _
    rw [greedyPath_succ, nearestUnvisited_radius_iff_void (config ω).2 hi]
    change Disjoint (config ω).1 (ball _ ρ \ _) ↔
      Disjoint ((config ω).1 ∩ (closure (pathHistory (v ω) n))ᶜ) (ball (v ω n) ρ)
    change Disjoint (config ω).1 (ball _ ρ \ _) ↔
      Disjoint ((config ω).1 \ closure (pathHistory (v ω) n)) (ball (v ω n) ρ)
    rw [hh, hclosed n,
      fresh_configuration_eq (config ω).2 hi, hend]
    simp only [Set.disjoint_left, mem_sdiff]
    tauto
  have hinner (ω : Ω) :
      μ {η | Y (ω, η) ∈ D} =
        P.indicator (fun w => ENNReal.ofReal (Real.exp (-freshJumpVolume n ρ w))) (v ω) := by
    by_cases hp : v ω ∈ P
    · rw [indicator_of_mem hp]
      let E := freshBallWindow (closure (pathHistory (v ω) n))
        isClosed_closure.measurableSet (v ω n) ρ
      have hset : {η | Y (ω, η) ∈ D} = {η | Disjoint (config η).1 E.1} := by
        ext η
        change (v ω ∈ P ∧ Disjoint
          ((config η).1 ∩ (closure (pathHistory (v ω) n))ᶜ) (ball (v ω n) ρ)) ↔ _
        simp only [hp, true_and, Set.disjoint_left, mem_inter_iff, mem_compl_iff,
          E, freshBallWindow, mem_sdiff]
        tauto
      rw [hset, hProcess.void_probability E]
      rfl
    · have hempty : {η | Y (ω, η) ∈ D} = ∅ := by
        ext η
        change (v ω ∈ P ∧ _) ↔ False
        simp only [hp, false_and]
      rw [hempty, measure_empty, indicator_of_notMem hp]
  calc
    _ = μ (X ⁻¹' D) := measure_congr hevent
    _ = (μ.map X) D := (Measure.map_apply hX hD).symm
    _ = ((μ.prod μ).map Y) D := by
      rw [hProcess.open_exterior_joint_law_of_measurable hc hd start n]
    _ = (μ.prod μ) (Y ⁻¹' D) := Measure.map_apply hY hD
    _ = ∫⁻ ω, μ {η | Y (ω, η) ∈ D} ∂μ := Measure.prod_apply (hD.preimage hY)
    _ = _ := lintegral_congr hinner

/-- Original count laws suffice: configuration measurability is supplied by
completion, rather than made an additional model premise. -/
theorem UnitPoissonCountLaw.conditional_jump_tail
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) (ρ : ℝ) {P : Set (Path d)} (hP : MeasurableSet P) :
    μ.completion {ω : NullMeasurableSpace Ω μ | greedyPrefix start n (config ω) ∈ P ∧
      ρ ≤ dist (greedyPath (config ω).1 start n) (greedyPath (config ω).1 start (n + 1))} =
      ∫⁻ ω : NullMeasurableSpace Ω μ,
        P.indicator (fun v => ENNReal.ofReal (Real.exp (-freshJumpVolume n ρ v)))
          (greedyPrefix start n (config ω)) ∂μ.completion :=
  hProcess.completion.conditional_jump_tail_of_measurable
    hProcess.configuration_measurable_completion hd start n ρ hP

end Capacity
