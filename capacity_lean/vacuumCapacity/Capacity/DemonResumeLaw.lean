import Capacity.DemonResume

/-! Exact conditional sampling of the entire demon suffix from fresh dust
outside its old history. The sampled demon retains its original policy,
external seed, global time, and full recorded history. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def resampledSuffix (π : Policy d D E) (n : ℕ)
    (p : (E × Record d) × Configuration d) : Path d :=
  resumePath (exteriorConfiguration n p.1.2 p.2).1 π p.1.1 n p.1.2

theorem measurable_resampledSuffix (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (resampledSuffix π n) :=
  (measurable_resumePath π hD n).comp
    (((measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_fst)

end Demon

set_option maxHeartbeats 800000 in
theorem UnitPoissonCountLaw.demon_resume_joint_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    (ν.prod μ).map (fun p : E × Ω =>
      (Demon.observation config π start n p,
        fun k => Demon.path (config p.2).1 π p.1 start (n + k))) =
    ((ν.prod μ).prod μ).map (fun p : (E × Ω) × Ω =>
      (Demon.observation config π start n p.1,
        Demon.resampledSuffix π n (Demon.observation config π start n p.1, config p.2))) := by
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
    (p.1, Demon.resumePath p.2.1 π p.1.1 n p.1.2)
  have hF : Measurable F := measurable_fst.prodMk
    ((Demon.measurable_resumePath π hD n).comp
      (measurable_snd.prodMk measurable_fst))
  have hlaw : M.map X = (M.prod μ).map Y :=
    hProcess.demon_open_exterior_joint_law hc hd ν π hD start n
  calc
    _ = (M.map X).map F := by
      rw [Measure.map_map hF hX]
      apply Measure.map_congr
      filter_upwards [hProcess.demon_fresh_closed_configuration_eq_ae hc hd ν π hD start]
        with p hp
      exact Prod.ext rfl (Demon.resumePath_exterior_eq π p.1 start (config p.2) n (hp n)).symm
    _ = ((M.prod μ).map Y).map F := by rw [hlaw]
    _ = _ := by rw [Measure.map_map hF hY]; rfl

end Capacity
