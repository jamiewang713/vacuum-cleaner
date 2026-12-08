import Capacity.PoissonFillIn
import Capacity.PoissonTranslation

/-! A natural, exactly prefix-preserving concatenation in the original Poisson
model. The fresh suffix has the correct law independently of the prefix. No
stretched-logarithmic estimate for its discrepancy is asserted here. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

def restartFilled {d : ℕ} (start : Space d) (n : ℕ)
    (q : Configuration d × Configuration d) : Configuration d :=
  spliceConfiguration (closure (sweptHistory q.1.1 start n)) q.1 q.2

def restartFresh {d : ℕ} (start : Space d) (n : ℕ)
    (q : Configuration d × Configuration d) : Path d :=
  greedyPath (restartFilled start n q).1 (greedyPath q.1.1 start n)

def restartIncrements {d : ℕ} (start : Space d) (n : ℕ)
    (q : Configuration d × Configuration d) : Path d :=
  fun k => restartFresh start n q k - greedyPath q.1.1 start n

def restartJoined {d : ℕ} (start : Space d) (n : ℕ)
    (q : Configuration d × Configuration d) : Path d :=
  fun k => if k ≤ n then greedyPath q.1.1 start k else restartFresh start n q (k - n)

theorem measurable_restartFilled {d : ℕ} (start : Space d) (n : ℕ) :
    Measurable (restartFilled start n) := by
  have h := (measurable_pathSpliceConfiguration n).comp
    (((measurable_greedyPrefix start n).comp measurable_fst).prodMk
      (measurable_fst.prodMk measurable_snd))
  have hh (q : Configuration d) :
      pathHistory (greedyPrefix start n q) n = sweptHistory q.1 start n :=
    (pathHistory_frozen (greedyPath q.1 start) n).trans (pathHistory_greedyPath q.1 start n)
  change Measurable (fun q : Configuration d × Configuration d =>
    spliceConfiguration (closure (sweptHistory q.1.1 start n)) q.1 q.2)
  simpa only [Function.comp_def, hh] using h

theorem measurable_restartFresh {d : ℕ} (start : Space d) (n : ℕ) :
    Measurable (restartFresh start n) :=
  measurable_greedyPath (measurable_restartFilled start n)
    (measurable_greedyPath_eval measurable_fst measurable_const n)

theorem measurable_restartIncrements {d : ℕ} (start : Space d) (n : ℕ) :
    Measurable (restartIncrements start n) :=
  measurable_pi_lambda _ (fun k =>
    ((measurable_pi_apply k).comp (measurable_restartFresh start n)).sub
      (measurable_greedyPath_eval measurable_fst measurable_const n))

theorem restartJoined_prefix {d : ℕ} (start : Space d) (n : ℕ)
    (q : Configuration d × Configuration d) {k : ℕ} (hk : k ≤ n) :
    restartJoined start n q k = greedyPath q.1.1 start k := by
  simp only [restartJoined, if_pos hk]

theorem restartJoined_suffix {d : ℕ} (start : Space d) (n k : ℕ)
    (q : Configuration d × Configuration d) :
    restartJoined start n q (n + k) =
      greedyPath q.1.1 start n + restartIncrements start n q k := by
  by_cases hk : k = 0
  · subst k
    simp [restartJoined, restartIncrements, restartFresh, greedyPath_zero]
  · have hnk : ¬ n + k ≤ n := by omega
    simp only [restartJoined, if_neg hnk, Nat.add_sub_cancel_left, restartIncrements]
    abel

/-- Recentring a fresh cleaner at any deterministic starting point gives the
same origin path law. This uses the derived translation invariance of the PPP. -/
theorem UnitPoissonCountLaw.centered_greedy_path_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (u : Space d) :
    μ.map (fun ω => fun k => greedyPath (config ω).1 u k - u) =
      poissonGreedyLaw μ config 0 := by
  apply Measure.ext
  intro B hB
  have hm : Measurable (fun v : Path d => fun k => v k - u) := by fun_prop
  have hp : Measurable (fun ω => fun k => greedyPath (config ω).1 u k - u) :=
    hm.comp (measurable_greedyPath hc measurable_const)
  rw [Measure.map_apply hp hB, poissonGreedyLaw,
    Measure.map_apply (measurable_greedyPath hc measurable_const) hB]
  have h := hProcess.greedy_path_event_translation u 0 (hB.preimage hm)
  simp only [add_zero, mem_preimage, add_sub_cancel_left] at h
  change μ {ω | (fun k => greedyPath (config ω).1 u k - u) ∈ B} =
    μ {ω | greedyPath (config ω).1 0 ∈ B}
  exact h

set_option maxHeartbeats 600000 in
/-- The constructed fresh increments are independent of the entire actual
prefix. In particular the joined path is a concatenation of two independent
fresh blocks, with exactly the original prefix, not an approximate copy. -/
theorem UnitPoissonCountLaw.restart_increments_joint_law_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    (μ.prod μ).map (fun p : Ω × Ω =>
      (greedyPrefix start n (config p.1),
        restartIncrements start n (config p.1, config p.2))) =
      (μ.map (fun ω => greedyPrefix start n (config ω))).prod
        (poissonGreedyLaw μ config 0) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (poissonGreedyLaw μ config 0) :=
    hProcess.greedyLaw_isProbabilityMeasure 0
  let v := fun ω => greedyPrefix start n (config ω)
  have hv : Measurable v := (measurable_greedyPrefix start n).comp hc
  let X := fun p : Ω × Ω => (v p.1, restartFilled start n (config p.1, config p.2))
  have hX : Measurable X := (hv.comp measurable_fst).prodMk
    ((measurable_restartFilled start n).comp
      ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  let shift := fun p : Path d × Configuration d =>
    (p.1, fun k => greedyPath p.2.1 (p.1 n) k - p.1 n)
  have hm : Measurable shift := by
    apply measurable_fst.prodMk
    apply measurable_pi_lambda
    intro k
    have hu : Measurable (fun p : Path d × Configuration d => p.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    have hg : Measurable (fun p : Path d × Configuration d =>
        greedyPath p.2.1 (p.1 n) k) := measurable_greedyPath_eval measurable_snd hu k
    exact hg.sub hu
  have hlaw : (μ.prod μ).map X = (μ.map v).prod (μ.map config) :=
    hProcess.fill_in_joint_law_of_measurable hc hd start n
  have hcomp : (fun p : Ω × Ω => (v p.1,
      restartIncrements start n (config p.1, config p.2))) = shift ∘ X := by
    funext p
    apply Prod.ext
    · rfl
    · funext k
      change greedyPath (restartFilled start n (config p.1, config p.2)).1
          (greedyPath (config p.1).1 start n) k - greedyPath (config p.1).1 start n =
        greedyPath (restartFilled start n (config p.1, config p.2)).1
          (greedyPrefix start n (config p.1) n) k - greedyPrefix start n (config p.1) n
      simp only [greedyPrefix, min_self]
  change (μ.prod μ).map (fun p : Ω × Ω => (v p.1,
      restartIncrements start n (config p.1, config p.2))) = _
  rw [hcomp, ← Measure.map_map hm hX, hlaw]
  apply Measure.ext_prod
  intro P B hP hB
  rw [Measure.map_apply hm (hP.prod hB), Measure.prod_prod,
    Measure.prod_apply ((hP.prod hB).preimage hm)]
  have hinner (w : Path d) :
      (μ.map config) {q | shift (w, q) ∈ P ×ˢ B} =
        P.indicator (fun _ => poissonGreedyLaw μ config 0 B) w := by
    by_cases hw : w ∈ P
    · simp only [shift, mem_prod, hw, true_and, indicator_of_mem hw]
      have hf : Measurable (fun q : Configuration d =>
          fun k => greedyPath q.1 (w n) k - w n) :=
        measurable_pi_lambda _ (fun k =>
          (measurable_greedyPath_eval measurable_id measurable_const k).sub measurable_const)
      change (μ.map config) ((fun q : Configuration d =>
        fun k => greedyPath q.1 (w n) k - w n) ⁻¹' B) = _
      rw [Measure.map_apply hc (hB.preimage hf)]
      have h := congrArg (fun ν : Measure (Path d) => ν B)
        (hProcess.centered_greedy_path_law hc (w n))
      have hfω : Measurable (fun ω => fun k => greedyPath (config ω).1 (w n) k - w n) :=
        measurable_pi_lambda _ (fun k =>
          (measurable_greedyPath_eval hc measurable_const k).sub measurable_const)
      rw [Measure.map_apply hfω hB] at h
      exact h
    · simp [shift, hw]
  calc
    _ = ∫⁻ w, P.indicator (fun _ => poissonGreedyLaw μ config 0 B) w ∂μ.map v :=
      lintegral_congr hinner
    _ = _ := by rw [lintegral_indicator_const hP, mul_comm]

/-- Completion supplies the only measurability used above, so the original
count laws are the full stochastic premises of this independent-suffix law. -/
theorem UnitPoissonCountLaw.restart_increments_joint_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    (μ.completion.prod μ.completion).map
      (fun p : NullMeasurableSpace Ω μ × NullMeasurableSpace Ω μ =>
        (greedyPrefix start n (config p.1),
          restartIncrements start n (config p.1, config p.2))) =
      (μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
        greedyPrefix start n (config ω))).prod
          (poissonGreedyLaw μ.completion (fun ω : NullMeasurableSpace Ω μ => config ω) 0) :=
  hProcess.completion.restart_increments_joint_law_of_measurable
    hProcess.configuration_measurable_completion hd start n

/-- For this coupling, exact continuation through H fails precisely when the
fresh filled cleaner selects a point of the closed old history. The equivalence
holds simultaneously for every fill configuration and every finite n,H. -/
theorem UnitPoissonCountLaw.restart_agreement_iff_avoids_ae
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d) :
    ∀ᵐ ω ∂μ, ∀ (copy : Configuration d) (n H : ℕ),
      (∀ k ≤ H, greedyPath (config ω).1 start (n + k) =
        restartFresh start n (config ω, copy) k) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ H → restartFresh start n (config ω, copy) k ∉
        closure (sweptHistory (config ω).1 start n)) := by
  filter_upwards [hProcess.ae_infinite hd,
    hProcess.fresh_closed_configuration_eq_ae hd start,
    hProcess.fill_in_continuation_ae hd start] with ω hi hclosed hcouple
  intro copy n H
  constructor
  · intro hagree k hk hkH
    have htime : n + k = (n + k - 1) + 1 := by omega
    have hmem : greedyPath (config ω).1 start (n + k) ∈ (config ω).1 := by
      rw [htime]
      exact (greedyPath_step_spec (config ω).2 hi start _).1
    have hnot : greedyPath (config ω).1 start (n + k) ∉ sweptHistory (config ω).1 start n := by
      intro h
      have h' := sweptHistory_mono (config ω).1 start (show n ≤ n + k - 1 by omega) h
      rw [htime] at h'
      exact next_point_not_mem_sweptHistory (config ω).2 hi start _ h'
    have hremaining : greedyPath (config ω).1 start (n + k) ∈
        (config ω).1 \ closure (sweptHistory (config ω).1 start n) := by
      rw [hclosed n]
      exact ⟨hmem, hnot⟩
    rw [← hagree k hkH]
    exact hremaining.2
  · exact hcouple copy n H

/-- A direct quantitative restart estimate from the original Poisson law.
Filling no point into K guarantees agreement for the entire infinite future.
The cost exp(-volume K) is explicit; it is not the desired stretched-log error. -/
theorem UnitPoissonCountLaw.restart_exact_probability_lower
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (-(volume (closure (sweptHistory (config ω).1 start n))).toReal)) ≤
        μ {η | ∀ k : ℕ, greedyPath (config ω).1 start (n + k) =
          restartFresh start n (config ω, config η) k} := by
  filter_upwards [hProcess.ae_infinite hd,
    hProcess.fresh_closed_configuration_eq_ae hd start] with ω hi hclosed
  intro n
  let K := closure (sweptHistory (config ω).1 start n)
  let E : PoissonWindow d := ⟨K, isClosed_closure.measurableSet,
    (sweptHistory_bounded (config ω).1 start n).closure⟩
  change ENNReal.ofReal (Real.exp (-(volume E.1).toReal)) ≤ _
  rw [← hProcess.void_probability E]
  apply measure_mono
  intro η hη k
  have hf : (restartFilled start n (config ω, config η)).1 = (config ω).1 \ K := by
    ext y
    simp only [restartFilled, spliceConfiguration, mem_union, mem_inter_iff, mem_compl_iff,
      mem_sdiff]
    have hno : ¬ (y ∈ (config η).1 ∧ y ∈ K) :=
      fun h => Set.disjoint_left.mp hη h.1 h.2
    tauto
  change greedyPath (config ω).1 start (n + k) =
    greedyPath (restartFilled start n (config ω, config η)).1
      (greedyPath (config ω).1 start n) k
  rw [hf, show (config ω).1 \ K = (config ω).1 \ sweptHistory (config ω).1 start n
    from hclosed n]
  exact (greedyPath_restart_outside_history (config ω).2 hi start n k).symm

end Capacity
