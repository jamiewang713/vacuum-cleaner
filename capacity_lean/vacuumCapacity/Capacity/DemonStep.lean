import Capacity.DemonPairMixture

/-! The conditional law of one completed search, including the updated seed
and full observed record. This is the transition used by sequential couplings;
its law is derived from the actual Poisson exploration. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def resampledStep (π : Policy d D E) (n : ℕ)
    (p : (E × Record d) × Configuration d) : E × Record d :=
  (p.1.1, observed (n + 1)
    (advance (exteriorConfiguration n p.1.2 p.2).1 π n p.1.1 p.1.2))

theorem measurable_resampledStep (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (resampledStep π n) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_observed (n + 1)).comp ((measurable_advance π hD n).comp
      (((measurable_exteriorConfiguration n).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_fst)))

theorem resampledStep_past (π : Policy d D E) (n : ℕ)
    (o : E × Record d) (q : Configuration d) :
    ((resampledStep π n (o, q)).1,
      observed n (resampledStep π n (o, q)).2) = (o.1, observed n o.2) := by
  simp only [resampledStep, observed_nested (Nat.le_succ n), observed_advance _ π _ _ le_rfl]

theorem resampledStep_exterior_eq (π : Policy d D E) (e : E) (start : Space d)
    (q : Configuration d) (n : ℕ)
    (hb : q.1 \ closure (swept q.1 π e start n) = q.1 \ swept q.1 π e start n) :
    resampledStep π n ((e, observedRecord π e start n q), q) =
      (e, observedRecord π e start (n + 1) q) := by
  apply Prod.ext
  · rfl
  · apply advance_observed_congr π e
    · exact observed_idempotent n _
    · have hh : history (observedRecord π e start n q) n = swept q.1 π e start n :=
        history_observed n _
      change (q.1 ∩ (closure (history (observedRecord π e start n q) n))ᶜ) \
        history (observedRecord π e start n q) n = q.1 \ swept q.1 π e start n
      rw [hh, ← sdiff_eq, hb]
      simp only [sdiff_sdiff_left, sup_idem]

def stepKernel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Kernel (E × Record d) (E × Record d) :=
  randomizedKernel μ (fun p : (E × Record d) × Ω => resampledStep π n (p.1, config p.2))
    ((measurable_resampledStep π hD n).comp (measurable_fst.prodMk (hc.comp measurable_snd)))

instance stepKernel_isMarkov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    IsMarkovKernel (stepKernel μ hc π hD n) := by
  unfold stepKernel
  infer_instance

end Demon

set_option maxHeartbeats 800000 in
theorem UnitPoissonCountLaw.demon_step_joint_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    (ν.prod μ).map (fun p : E × Ω =>
      (Demon.observation config π start n p, Demon.observation config π start (n + 1) p)) =
    ((ν.prod μ).prod μ).map (fun p : (E × Ω) × Ω =>
      (Demon.observation config π start n p.1,
        Demon.resampledStep π n (Demon.observation config π start n p.1, config p.2))) := by
  let M := ν.prod μ
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  let X := fun p : E × Ω => (o p, Demon.exteriorConfiguration n (o p).2 (config p.2))
  let Y := fun p : (E × Ω) × Ω =>
    (o p.1, Demon.exteriorConfiguration n (o p.1).2 (config p.2))
  have hX : Measurable X := ho.prodMk
    ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp ho).prodMk (hc.comp measurable_snd)))
  have hY : Measurable Y := (ho.comp measurable_fst).prodMk
    ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp (ho.comp measurable_fst)).prodMk (hc.comp measurable_snd)))
  let F := fun p : (E × Demon.Record d) × Configuration d =>
    (p.1, (p.1.1, Demon.observed (n + 1) (Demon.advance p.2.1 π n p.1.1 p.1.2)))
  have hF : Measurable F := measurable_fst.prodMk
    ((measurable_fst.comp measurable_fst).prodMk ((Demon.measurable_observed (n + 1)).comp
      ((Demon.measurable_advance π hD n).comp (measurable_snd.prodMk measurable_fst))))
  have hlaw : M.map X = (M.prod μ).map Y :=
    hProcess.demon_open_exterior_joint_law hc hd ν π hD start n
  calc
    _ = (M.map X).map F := by
      rw [Measure.map_map hF hX]
      apply Measure.map_congr
      filter_upwards [hProcess.demon_fresh_closed_configuration_eq_ae hc hd ν π hD start]
        with p hp
      exact Prod.ext rfl (Demon.resampledStep_exterior_eq π p.1 start (config p.2) n (hp n)).symm
    _ = ((M.prod μ).map Y).map F := by rw [hlaw]
    _ = _ := by rw [Measure.map_map hF hY]; rfl

theorem UnitPoissonCountLaw.demon_step_kernel_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    (ν.prod μ).map (fun p : E × Ω =>
      (Demon.observation config π start n p, Demon.observation config π start (n + 1) p)) =
      ((ν.prod μ).map (Demon.observation config π start n)) ⊗ₘ Demon.stepKernel μ hc π hD n := by
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  let X := fun p : (E × Ω) × Ω => (o p.1, p.2)
  have hX : Measurable X := (ho.comp measurable_fst).prodMk measurable_snd
  have hprod : ((ν.prod μ).prod μ).map X = ((ν.prod μ).map o).prod μ := by
    have h := (Measure.map_prod_map (ν.prod μ) μ ho measurable_id).symm
    rw [Measure.map_id] at h
    exact h
  let f := fun p : (E × Demon.Record d) × Ω => Demon.resampledStep π n (p.1, config p.2)
  have hf : Measurable f := (Demon.measurable_resampledStep π hD n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd))
  let F := fun p : (E × Demon.Record d) × Ω => (p.1, f p)
  have hF : Measurable F := measurable_fst.prodMk hf
  calc
    _ = ((ν.prod μ).prod μ).map (F ∘ X) :=
      hProcess.demon_step_joint_law hc hd ν π hD start n
    _ = (((ν.prod μ).prod μ).map X).map F := (Measure.map_map hF hX).symm
    _ = (((ν.prod μ).map o).prod μ).map F := by rw [hprod]
    _ = _ := (randomizedKernel_prod_law μ ((ν.prod μ).map o) f hf).symm

theorem UnitPoissonCountLaw.demon_step_kernel_marginal
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    (((ν.prod μ).map (Demon.observation config π start n)) ⊗ₘ
      Demon.stepKernel μ hc π hD n).map Prod.snd =
        (ν.prod μ).map (Demon.observation config π start (n + 1)) := by
  rw [← hProcess.demon_step_kernel_law hc hd ν π hD start n,
    Measure.map_map measurable_snd
      ((Demon.measurable_observation hc π hD start n).prodMk
        (Demon.measurable_observation hc π hD start (n + 1)))]
  rfl

end Capacity
