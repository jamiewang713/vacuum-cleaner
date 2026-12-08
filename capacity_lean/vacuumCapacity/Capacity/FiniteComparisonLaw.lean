import Capacity.ConditionalJumpLaw
import Capacity.PoissonPrefixConcatenation
import Capacity.PoissonEndpointBound

/-! Finite exploration driven by independent Poisson draws, jointly with a
reference walk having independent increments of the original first-jump law.
All transition identities are derived from the original count laws. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

def appendFrozen {d : ℕ} (n : ℕ) (v : Path d) (x : Space d) : Path d :=
  fun k => if k ≤ n then v k else x

theorem measurable_appendFrozen {d : ℕ} (n : ℕ) :
    Measurable (fun p : Path d × Space d => appendFrozen n p.1 p.2) := by
  apply measurable_pi_lambda
  intro k
  by_cases hk : k ≤ n
  · simp only [appendFrozen, if_pos hk]
    fun_prop
  · simp only [appendFrozen, if_neg hk]
    exact measurable_snd

theorem appendFrozen_greedyPrefix {d : ℕ} (start : Space d) (n : ℕ)
    (q : Configuration d) :
    appendFrozen n (greedyPrefix start n q) (greedyPath q.1 start (n + 1)) =
      greedyPrefix start (n + 1) q := by
  funext k
  by_cases hk : k ≤ n
  · simp only [appendFrozen, if_pos hk, greedyPrefix, min_eq_left hk,
      min_eq_left (show k ≤ n + 1 by omega)]
  · simp only [appendFrozen, if_neg hk, greedyPrefix,
      min_eq_right (show n + 1 ≤ k by omega)]

/-- Canonical law of a frozen reference path with independent increments. -/
def iidReferencePathLaw {d : ℕ} (ν : Measure (Space d)) (start : Space d) :
    ℕ → Measure (Path d)
  | 0 => Measure.dirac (fun _ => start)
  | n + 1 => ((iidReferencePathLaw ν start n).prod ν).map
      (fun p => appendFrozen n p.1 (p.1 n + p.2))

theorem iidReferencePathLaw_probability {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (start : Space d) (n : ℕ) :
    IsProbabilityMeasure (iidReferencePathLaw ν start n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac _); infer_instance
  | succ n ih =>
      have := ih
      exact Measure.isProbabilityMeasure_map
        ((measurable_appendFrozen n).comp (measurable_fst.prodMk
          (((measurable_pi_apply n).comp measurable_fst).add measurable_snd))).aemeasurable

/-- One shared Poisson draw supplies both the actual next point outside its
history and an independent reference increment, recentered at the actual endpoint. -/
def finiteComparisonStep {d : ℕ} (n : ℕ)
    (p : (Path d × Path d) × Configuration d) : Path d × Path d :=
  (appendFrozen n p.1.1 (prefixNextPoint n (p.1.1, p.2)),
    appendFrozen n p.1.2 (p.1.2 n + (greedyPath p.2.1 (p.1.1 n) 1 - p.1.1 n)))

theorem measurable_finiteComparisonStep {d : ℕ} (n : ℕ) :
    Measurable (finiteComparisonStep (d := d) n) := by
  have hv : Measurable (fun p : (Path d × Path d) × Configuration d => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hw : Measurable (fun p : (Path d × Path d) × Configuration d => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hu : Measurable (fun p : (Path d × Path d) × Configuration d => p.1.1 n) :=
    (measurable_pi_apply n).comp hv
  exact ((measurable_appendFrozen n).comp (hv.prodMk
    ((measurable_prefixNextPoint n).comp (hv.prodMk measurable_snd)))).prodMk
      ((measurable_appendFrozen n).comp (hw.prodMk
        (((measurable_pi_apply n).comp hw).add
          ((measurable_greedyPath_eval measurable_snd hu 1).sub hu))))

def finiteComparisonLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (start : Space d) :
    ℕ → Measure (Path d × Path d)
  | 0 => Measure.dirac ((fun _ => start), (fun _ => start))
  | n + 1 => ((finiteComparisonLaw μ config start n).prod μ).map
      (fun p => finiteComparisonStep n (p.1, config p.2))

theorem measurable_finiteComparisonSample {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config) (n : ℕ) :
    Measurable (fun p : (Path d × Path d) × Ω => finiteComparisonStep n (p.1, config p.2)) :=
  (measurable_finiteComparisonStep n).comp (measurable_fst.prodMk (hc.comp measurable_snd))

theorem finiteComparisonLaw_probability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hc : Measurable config) (start : Space d) (n : ℕ) :
    IsProbabilityMeasure (finiteComparisonLaw μ config start n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac _); infer_instance
  | succ n ih =>
      have := ih
      exact Measure.isProbabilityMeasure_map (measurable_finiteComparisonSample hc n).aemeasurable

theorem UnitPoissonCountLaw.centered_first_jump_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (u : Space d) :
    μ.map (fun ω => greedyPath (config ω).1 u 1 - u) = poissonFirstJumpLaw μ config := by
  have h := congrArg (fun ν : Measure (Path d) => ν.map (fun v => v 1))
    (hProcess.centered_greedy_path_law hc u)
  have hm : Measurable (fun ω => fun k => greedyPath (config ω).1 u k - u) :=
    measurable_pi_lambda _ (fun k =>
      (measurable_greedyPath_eval hc measurable_const k).sub measurable_const)
  rw [Measure.map_map (measurable_pi_apply 1) hm, poissonGreedyLaw,
    Measure.map_map (measurable_pi_apply 1) (measurable_greedyPath hc measurable_const)] at h
  exact h

/-- The fresh reference increment is independent of any previously sampled
state, even though it is drawn around a state-dependent actual endpoint. -/
theorem UnitPoissonCountLaw.fresh_increment_joint_law
    {d : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (θ : Measure X) [IsProbabilityMeasure θ] (u : X → Space d) (hu : Measurable u) :
    (θ.prod μ).map (fun p : X × Ω =>
      (p.1, greedyPath (config p.2).1 (u p.1) 1 - u p.1)) =
        θ.prod (poissonFirstJumpLaw μ config) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (poissonFirstJumpLaw μ config) := hProcess.firstJumpLaw_probability
  have hm : Measurable (fun p : X × Ω =>
      (p.1, greedyPath (config p.2).1 (u p.1) 1 - u p.1)) :=
    measurable_fst.prodMk ((measurable_greedyPath_eval
      (hc.comp measurable_snd) (hu.comp measurable_fst) 1).sub (hu.comp measurable_fst))
  apply Measure.ext_prod
  intro P B hP hB
  rw [Measure.map_apply hm (hP.prod hB), Measure.prod_prod,
    Measure.prod_apply ((hP.prod hB).preimage hm)]
  have hinner (x : X) :
      μ {ω | x ∈ P ∧ greedyPath (config ω).1 (u x) 1 - u x ∈ B} =
        P.indicator (fun _ => poissonFirstJumpLaw μ config B) x := by
    by_cases hx : x ∈ P
    · simp only [hx, true_and, indicator_of_mem hx]
      have h := congrArg (fun ν : Measure (Space d) => ν B)
        (hProcess.centered_first_jump_law hc (u x))
      have hf : Measurable (fun ω => greedyPath (config ω).1 (u x) 1 - u x) :=
        (measurable_greedyPath_eval hc measurable_const 1).sub measurable_const
      rw [Measure.map_apply hf hB] at h
      exact h
    · simp [hx]
  calc
    _ = ∫⁻ x, P.indicator (fun _ => poissonFirstJumpLaw μ config B) x ∂θ :=
      lintegral_congr hinner
    _ = _ := by rw [lintegral_indicator_const hP, mul_comm]

/-- Applying the independent exterior sampler once reproduces the next actual
prefix. This is the proved transition law, pushed through prefix extension. -/
theorem UnitPoissonCountLaw.sampled_prefix_step_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    ((μ.map (fun ω => greedyPrefix start n (config ω))).prod μ).map
      (fun p : Path d × Ω => appendFrozen n p.1 (prefixNextPoint n (p.1, config p.2))) =
        μ.map (fun ω => greedyPrefix start (n + 1) (config ω)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hv : Measurable (fun ω => greedyPrefix start n (config ω)) :=
    (measurable_greedyPrefix start n).comp hc
  have hj : Measurable (fun ω =>
      (greedyPrefix start n (config ω), greedyPath (config ω).1 start (n + 1))) :=
    hv.prodMk (measurable_greedyPath_eval hc measurable_const (n + 1))
  have hs : Measurable (fun p : Path d × Ω =>
      appendFrozen n p.1 (prefixNextPoint n (p.1, config p.2))) :=
    (measurable_appendFrozen n).comp (measurable_fst.prodMk
      ((measurable_prefixNextPoint n).comp (measurable_fst.prodMk (hc.comp measurable_snd))))
  have hy : Measurable (fun p : Ω × Ω => (greedyPrefix start n (config p.1),
      prefixNextPoint n (greedyPrefix start n (config p.1), config p.2))) :=
    (hv.comp measurable_fst).prodMk ((measurable_prefixNextPoint n).comp
      ((hv.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  have h := congrArg (fun ν : Measure (Path d × Space d) =>
      ν.map (fun p => appendFrozen n p.1 p.2))
    (hProcess.next_point_joint_law_of_measurable hc hd start n)
  rw [Measure.map_map (measurable_appendFrozen n) hj,
    Measure.map_map (measurable_appendFrozen n) hy] at h
  have hprod := Measure.map_prod_map μ μ hv measurable_id
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map hs (hv.prodMap measurable_id)]
  calc
    _ = μ.map (fun ω => appendFrozen n (greedyPrefix start n (config ω))
        (greedyPath (config ω).1 start (n + 1))) := h.symm
    _ = _ := by simp only [appendFrozen_greedyPrefix]

/-- The first marginal is the actual Poisson cleaner's entire finite prefix. -/
theorem UnitPoissonCountLaw.finiteComparisonLaw_actual_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    (finiteComparisonLaw μ config start n).map Prod.fst =
      μ.map (fun ω => greedyPrefix start n (config ω)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  induction n with
  | zero =>
      have heq : (fun ω : Ω => greedyPrefix start 0 (config ω)) =
          (fun _ω : Ω => fun _k : ℕ => start) := by
        funext ω k
        simp only [greedyPrefix, min_zero, greedyPath_zero]
      rw [heq]
      simp [finiteComparisonLaw]
  | succ n ih =>
      have := finiteComparisonLaw_probability μ hc start n
      let f := fun p : Path d × Ω =>
        appendFrozen n p.1 (prefixNextPoint n (p.1, config p.2))
      have hf : Measurable f := (measurable_appendFrozen n).comp
        (measurable_fst.prodMk ((measurable_prefixNextPoint n).comp
          (measurable_fst.prodMk (hc.comp measurable_snd))))
      have hprod := Measure.map_prod_map (finiteComparisonLaw μ config start n) μ
        (measurable_fst (α := Path d) (β := Path d)) measurable_id
      rw [Measure.map_id] at hprod
      rw [finiteComparisonLaw, Measure.map_map measurable_fst
        (measurable_finiteComparisonSample hc n)]
      calc
        _ = (((finiteComparisonLaw μ config start n).map Prod.fst).prod μ).map f := by
          rw [hprod, Measure.map_map hf (measurable_fst.prodMap measurable_id)]
          rfl
        _ = _ := by
          rw [ih]
          exact hProcess.sampled_prefix_step_law hc hd start n

/-- The second marginal is the canonical independent-increment reference path.
This assertion does not identify the actual greedy increments as independent. -/
theorem UnitPoissonCountLaw.finiteComparisonLaw_reference_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (start : Space d) (n : ℕ) :
    (finiteComparisonLaw μ config start n).map Prod.snd =
      iidReferencePathLaw (poissonFirstJumpLaw μ config) start n := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (poissonFirstJumpLaw μ config) := hProcess.firstJumpLaw_probability
  induction n with
  | zero => simp [finiteComparisonLaw, iidReferencePathLaw]
  | succ n ih =>
      have := finiteComparisonLaw_probability μ hc start n
      let f := fun p : (Path d × Path d) × Space d =>
        appendFrozen n p.1.2 (p.1.2 n + p.2)
      have hf : Measurable f := (measurable_appendFrozen n).comp
        ((measurable_snd.comp measurable_fst).prodMk
          (((measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)).add measurable_snd))
      let inc := fun p : (Path d × Path d) × Ω =>
        (p.1, greedyPath (config p.2).1 (p.1.1 n) 1 - p.1.1 n)
      have hinc : Measurable inc := measurable_fst.prodMk
        ((measurable_greedyPath_eval (hc.comp measurable_snd)
          ((measurable_pi_apply n).comp (measurable_fst.comp measurable_fst)) 1).sub
            ((measurable_pi_apply n).comp (measurable_fst.comp measurable_fst)))
      have hlaw := hProcess.fresh_increment_joint_law hc
        (finiteComparisonLaw μ config start n) (fun p => p.1 n)
          ((measurable_pi_apply n).comp measurable_fst)
      let g := fun p : Path d × Space d => appendFrozen n p.1 (p.1 n + p.2)
      have hg : Measurable g := (measurable_appendFrozen n).comp
        (measurable_fst.prodMk (((measurable_pi_apply n).comp measurable_fst).add measurable_snd))
      have hprod := Measure.map_prod_map (finiteComparisonLaw μ config start n)
        (poissonFirstJumpLaw μ config) (measurable_snd (α := Path d) (β := Path d)) measurable_id
      rw [Measure.map_id] at hprod
      rw [finiteComparisonLaw, Measure.map_map measurable_snd
        (measurable_finiteComparisonSample hc n)]
      calc
        _ = (((finiteComparisonLaw μ config start n).prod μ).map inc).map f := by
          rw [Measure.map_map hf hinc]
          rfl
        _ = ((finiteComparisonLaw μ config start n).prod (poissonFirstJumpLaw μ config)).map f := by
          rw [hlaw]
        _ = (((finiteComparisonLaw μ config start n).map Prod.snd).prod
            (poissonFirstJumpLaw μ config)).map g := by
          rw [hprod, Measure.map_map hg (measurable_snd.prodMap measurable_id)]
          rfl
        _ = _ := by rw [ih]; rfl

end Capacity
