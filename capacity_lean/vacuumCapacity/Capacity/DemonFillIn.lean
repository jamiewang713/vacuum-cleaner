import Capacity.DemonExteriorLaw
import Capacity.PoissonFillIn

/-! Fill the closed demon history with independent Poisson dust. The resulting
full configuration has the original Poisson law independently of the seed and
complete observed record. Boundary compatibility with actual continuation is
a separate step: the fill here uses the closure of the swept history. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity
namespace Demon

theorem measurable_recordSplice {d : ℕ} (n : ℕ) :
    Measurable (fun p : Record d × (Configuration d × Configuration d) =>
      spliceConfiguration (closure (history p.1 n)) p.2.1 p.2.2) := by
  apply (measurable_configuration_iff _).mpr
  intro F
  simp only [configurationCount_splice]
  simp_rw [configurationCount_restrict_complement (closure (history _ n))]
  have hl : Measurable (fun p : Record d × (Configuration d × Configuration d) =>
      configurationCount F (exteriorConfiguration n p.1 p.2.1)) :=
    (measurable_configurationCount F).comp ((measurable_exteriorConfiguration n).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hr : Measurable (fun p : Record d × (Configuration d × Configuration d) =>
      configurationCount F (exteriorConfiguration n p.1 p.2.2)) :=
    (measurable_configurationCount F).comp ((measurable_exteriorConfiguration n).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  exact hl.add (((measurable_configurationCount F).comp
    (measurable_snd.comp measurable_snd)).sub hr)

end Demon

set_option maxHeartbeats 800000 in
theorem UnitPoissonCountLaw.demon_fill_in_joint_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    ((ν.prod μ).prod μ).map (fun p : (E × Ω) × Ω =>
      (Demon.observation config π start n p.1,
        spliceConfiguration (closure (Demon.swept (config p.1.2).1 π p.1.1 start n))
          (config p.1.2) (config p.2))) =
    ((ν.prod μ).map (Demon.observation config π start n)).prod (μ.map config) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let M := ν.prod μ
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  have hh (p : E × Ω) :
      Demon.history (o p).2 n = Demon.swept (config p.2).1 π p.1 start n :=
    Demon.history_observed n _
  let X := fun p : E × Ω => (o p, Demon.exteriorConfiguration n (o p).2 (config p.2))
  let Y := fun p : (E × Ω) × Ω =>
    (o p.1, Demon.exteriorConfiguration n (o p.1).2 (config p.2))
  have hX : Measurable X := ho.prodMk
    ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp ho).prodMk (hc.comp measurable_snd)))
  have hY : Measurable Y := (ho.comp measurable_fst).prodMk
    ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp (ho.comp measurable_fst)).prodMk (hc.comp measurable_snd)))
  have hlaw : M.map X = (M.prod μ).map Y :=
    hProcess.demon_open_exterior_joint_law hc hd ν π hD start n
  let filled := fun p : (E × Ω) × Ω =>
    spliceConfiguration (closure (Demon.history (o p.1).2 n)) (config p.1.2) (config p.2)
  have hf : Measurable filled := (Demon.measurable_recordSplice n).comp
    ((measurable_snd.comp (ho.comp measurable_fst)).prodMk
      ((hc.comp (measurable_snd.comp measurable_fst)).prodMk (hc.comp measurable_snd)))
  have hpair : Measurable (fun p : (E × Ω) × Ω => (o p.1, filled p)) :=
    (ho.comp measurable_fst).prodMk hf
  change (M.prod μ).map (fun p : (E × Ω) × Ω =>
    (o p.1, spliceConfiguration (closure (Demon.swept (config p.1.2).1 π p.1.1 start n))
      (config p.1.2) (config p.2))) = (M.map o).prod (μ.map config)
  simp_rw [← hh]
  change (M.prod μ).map (fun p : (E × Ω) × Ω => (o p.1, filled p)) =
    (M.map o).prod (μ.map config)
  apply Measure.ext_prod
  intro P C hP hC
  rw [Measure.map_apply hpair (hP.prod hC), Measure.prod_prod,
    Measure.map_apply ho hP, Measure.map_apply hc hC]
  let G := fun q : (E × Demon.Record d) × Configuration d =>
    μ {η | q.1 ∈ P ∧
      spliceConfiguration (closure (Demon.history q.1.2 n)) q.2 (config η) ∈ C}
  have htest : MeasurableSet {p : ((E × Demon.Record d) × Configuration d) × Ω |
      p.1.1 ∈ P ∧ spliceConfiguration (closure (Demon.history p.1.1.2 n))
        p.1.2 (config p.2) ∈ C} :=
    (hP.preimage (measurable_fst.comp measurable_fst)).inter
      (hC.preimage ((Demon.measurable_recordSplice n).comp
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (hc.comp measurable_snd)))))
  have hG : Measurable G := measurable_measure_prodMk_left htest
  have hinner (p : E × Ω) : (∫⁻ η, G (Y (p, η)) ∂μ) =
      P.indicator (fun _ => μ (config ⁻¹' C)) (o p) := by
    by_cases hp : o p ∈ P
    · simp only [G, Y, Demon.exteriorConfiguration, spliceConfiguration_restrict_left,
        hp, true_and, Set.indicator_of_mem hp]
      have hsp : Measurable (fun q : Ω × Ω =>
          spliceConfiguration (closure (Demon.history (o p).2 n)) (config q.1) (config q.2)) :=
        (measurable_spliceConfiguration isClosed_closure.measurableSet).comp
          ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd))
      have ht := hC.preimage hsp
      have hcpl := congrArg (fun ξ : Measure (Configuration d) => ξ C)
        (hProcess.splice_configuration_law_of_measurable hc
          (A := closure (Demon.history (o p).2 n)) isClosed_closure.measurableSet)
      rw [Measure.map_apply hsp hC, Measure.map_apply hc hC, Measure.prod_apply ht] at hcpl
      exact hcpl
    · simp [G, Y, hp]
  calc
    _ = ∫⁻ p, G (X p) ∂M := by
      rw [Measure.prod_apply ((hP.prod hC).preimage hpair)]
      apply lintegral_congr
      intro p
      simp only [G, X, Demon.exteriorConfiguration, spliceConfiguration_restrict_left]
      rfl
    _ = ∫⁻ q, G q ∂M.map X := (lintegral_map hG hX).symm
    _ = ∫⁻ q, G q ∂(M.prod μ).map Y := by rw [hlaw]
    _ = ∫⁻ p, G (Y p) ∂M.prod μ := lintegral_map hG hY
    _ = ∫⁻ p, ∫⁻ η, G (Y (p, η)) ∂μ ∂M := lintegral_prod _ (hG.comp hY).aemeasurable
    _ = ∫⁻ p, P.indicator (fun _ => μ (config ⁻¹' C)) (o p) ∂M := lintegral_congr hinner
    _ = _ := by rw [lintegral_indicator_const_comp ho hP, mul_comm]

end Capacity
