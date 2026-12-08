import Capacity.DemonPoissonRestart

/-! Recenter the filled cleaner at the current endpoint. Its full increment
path has the virgin origin-cleaner law independently of the demon's observed
history and external seed. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem UnitPoissonCountLaw.centered_path_product_law
    {d : ℕ} {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (σ : Measure A) [IsFiniteMeasure σ] {u : A → Space d} (hu : Measurable u) :
    (σ.prod (μ.map config)).map
      (fun p : A × Configuration d => (p.1, fun k => greedyPath p.2.1 (u p.1) k - u p.1)) =
      σ.prod (poissonGreedyLaw μ config 0) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (poissonGreedyLaw μ config 0) :=
    hProcess.greedyLaw_isProbabilityMeasure 0
  let f := fun p : A × Configuration d => (p.1, fun k => greedyPath p.2.1 (u p.1) k - u p.1)
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_pi_lambda _ (fun k =>
      (measurable_greedyPath_eval measurable_snd (hu.comp measurable_fst) k).sub
        (hu.comp measurable_fst)))
  apply Measure.ext_prod
  intro P B hP hB
  rw [Measure.map_apply hf (hP.prod hB), Measure.prod_prod,
    Measure.prod_apply ((hP.prod hB).preimage hf)]
  have hinner (a : A) : (μ.map config) {q | f (a, q) ∈ P ×ˢ B} =
      P.indicator (fun _ => poissonGreedyLaw μ config 0 B) a := by
    by_cases ha : a ∈ P
    · simp only [f, mem_prod, ha, true_and, indicator_of_mem ha]
      have hg : Measurable (fun q : Configuration d => fun k => greedyPath q.1 (u a) k - u a) :=
        measurable_pi_lambda _ (fun k =>
          (measurable_greedyPath_eval measurable_id measurable_const k).sub measurable_const)
      have hset : MeasurableSet {q : Configuration d |
          (fun k => greedyPath q.1 (u a) k - u a) ∈ B} := hB.preimage hg
      rw [Measure.map_apply hc hset]
      have h := congrArg (fun ρ : Measure (Path d) => ρ B)
        (hProcess.centered_greedy_path_law hc (u a))
      have hω : Measurable (fun ω => fun k => greedyPath (config ω).1 (u a) k - u a) :=
        hg.comp hc
      rw [Measure.map_apply hω hB] at h
      exact h
    · simp [f, ha]
  calc
    _ = ∫⁻ a, P.indicator (fun _ => poissonGreedyLaw μ config 0 B) a ∂σ :=
      lintegral_congr hinner
    _ = _ := by rw [lintegral_indicator_const hP, mul_comm]

namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def restartIncrements (π : Policy d D E) (start : Space d) (n : ℕ)
    (p : (Configuration d × E) × Configuration d) : Path d :=
  fun k => closedFreshPath π start n p k - path p.1.1.1 π p.1.2 start n

theorem measurable_restartIncrements (π : Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) : Measurable (restartIncrements π start n) :=
  measurable_pi_lambda _ (fun k =>
    ((measurable_pi_apply k).comp (measurable_closedFreshPath π hD start n)).sub
      (((measurable_pi_apply n).comp (measurable_path π hD start)).comp measurable_fst))

end Demon

set_option maxHeartbeats 800000 in
theorem UnitPoissonCountLaw.demon_restart_increments_joint_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    ((ν.prod μ).prod μ).map (fun p : (E × Ω) × Ω =>
      (Demon.observation config π start n p.1,
        Demon.restartIncrements π start n ((config p.1.2, p.1.1), config p.2))) =
      ((ν.prod μ).map (Demon.observation config π start n)).prod
        (poissonGreedyLaw μ config 0) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let M := ν.prod μ
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  let X := fun p : (E × Ω) × Ω =>
    (o p.1, Demon.closedFilled π start n ((config p.1.2, p.1.1), config p.2))
  have hX : Measurable X := (ho.comp measurable_fst).prodMk
    ((Demon.measurable_closedFilled π hD start n).comp
      (((hc.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_fst)).prodMk (hc.comp measurable_snd)))
  let u := fun z : E × Demon.Record d => z.2.2 n
  have hu : Measurable u := by fun_prop
  let shift := fun p : (E × Demon.Record d) × Configuration d =>
    (p.1, fun k => greedyPath p.2.1 (u p.1) k - u p.1)
  have hs : Measurable shift := measurable_fst.prodMk
    (measurable_pi_lambda _ (fun k =>
      (measurable_greedyPath_eval measurable_snd (hu.comp measurable_fst) k).sub
        (hu.comp measurable_fst)))
  have hlaw : (M.prod μ).map X = (M.map o).prod (μ.map config) :=
    hProcess.demon_fill_in_joint_law hc hd ν π hD start n
  have hcomp : (fun p : (E × Ω) × Ω =>
      (o p.1, Demon.restartIncrements π start n ((config p.1.2, p.1.1), config p.2))) =
        shift ∘ X := by
    funext p
    apply Prod.ext
    · rfl
    · funext k
      simp only [shift, X, u, o, Demon.observation, Demon.observedRecord,
        Demon.observed_endpoint, Demon.restartIncrements, Demon.closedFreshPath, Demon.path,
        Function.comp_apply]
  change (M.prod μ).map (fun p : (E × Ω) × Ω =>
    (o p.1, Demon.restartIncrements π start n ((config p.1.2, p.1.1), config p.2))) = _
  rw [hcomp, ← Measure.map_map hs hX, hlaw]
  exact hProcess.centered_path_product_law hc (M.map o) hu

end Capacity
