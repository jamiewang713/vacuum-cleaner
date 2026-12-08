import Capacity.PoissonFirstPointMarked
import Capacity.ExpandedMarkedExploration
import Capacity.ConditionalJumpLaw

/-! The actual conditional marked-volume exponential inequality, obtained
from the first-point calculation and the proved conditional Poisson exterior
law. No coupling, access, H1, H2, or compensator hypothesis is needed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Classical
namespace Capacity

theorem pathHistory_bounded {d : ℕ} (v : Path d) (n : ℕ) :
    Bornology.IsBounded (pathHistory v n) := by
  induction n with
  | zero => exact Bornology.isBounded_singleton
  | succ n ih =>
    exact ih.union (Bornology.isBounded_singleton.union (Bornology.isBounded_singleton.union isBounded_ball))

namespace Parameters

def markedStepTilt {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (n : ℕ) (v : Path d) (z : Space d) : ℝ :=
  Real.exp ((volume (p.expandedMarkedSweep law q n v z)).toReal / 2) *
    (if p.expandedDiscoveryMark law q n v z then (1 / 2 : ℝ) else 1)

theorem markedStepTilt_nonneg {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (n : ℕ) (v : Path d) (z : Space d) :
    0 ≤ p.markedStepTilt law q n v z := by
  unfold markedStepTilt
  split_ifs <;> positivity

theorem measurable_markedStepTilt {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (n : ℕ) :
    Measurable (fun vz : Path d × Space d => p.markedStepTilt law q n vz.1 vz.2) := by
  exact (Real.measurable_exp.comp ((p.measurable_expandedMarkedSweep_volume law q n).ennreal_toReal.div_const 2)).mul
    (Measurable.ite (p.measurableSet_expandedDiscoveryMark law q n) measurable_const measurable_const)

theorem fixed_prefix_marked_exponential {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (p : Parameters d)
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (law : FreshLaw d) (q : ℝ≥0∞) (n : ℕ) (v : Path d) :
    ∫⁻ ω, ENNReal.ofReal (p.markedStepTilt law q n v (prefixNextPoint n (v, config ω))) ∂μ ≤ 1 := by
  let K := closure (pathHistory v n)
  let M := {z | p.expandedDiscoveryMark law q n v z}
  have hM : MeasurableSet M :=
    (p.measurableSet_expandedDiscoveryMark law q n).preimage (measurable_const.prodMk measurable_id)
  have hi := hProcess.first_point_marked_exponential_of_measurable hc hd K isClosed_closure.measurableSet
    (pathHistory_bounded v n).closure (v n) (subset_closure (pathHistory_current_mem v n)) hM
  have he (z : Space d) : p.expandedMarkedSweep law q n v z =
      (ball (v n) (dist (v n) z) \ K) ∩ M := by
    ext x
    simp only [expandedMarkedSweep, mem_ofPred_eq, mem_inter_iff, mem_sdiff, K, M]
    tauto
  convert hi using 1
  simp only [markedStepTilt, firstPointMarkedTilt, he, prefixNextPoint,
    pathExteriorConfiguration, restrictConfiguration, sdiff_eq_compl_inter,
    inter_comm Kᶜ, M, K, mem_ofPred_eq]
  apply lintegral_congr
  intro ω
  congr 2

/-- Event form of E[exp(DeltaV/2) 2^(-DeltaK) | revealed prefix] <= 1. -/
theorem conditional_marked_exponential_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (p : Parameters d)
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (law : FreshLaw d) (q : ℝ≥0∞) (start : Space d) (n : ℕ)
    {B : Set Ω} (hB : MeasurableSet[greedyPrefixInformation config start n] B) :
    ∫⁻ ω in B, ENNReal.ofReal (p.markedStepTilt law q n
      (greedyPrefix start n (config ω)) (greedyPath (config ω).1 start (n + 1))) ∂μ ≤ μ B := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  obtain ⟨P, hP, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  let v := fun ω => greedyPrefix start n (config ω)
  let X := fun ω => (v ω, greedyPath (config ω).1 start (n + 1))
  let Y := fun pair : Ω × Ω => (v pair.1, prefixNextPoint n (v pair.1, config pair.2))
  let G : Path d × Space d → ℝ≥0∞ :=
    (Prod.fst ⁻¹' P).indicator (fun vz => ENNReal.ofReal (p.markedStepTilt law q n vz.1 vz.2))
  have hv : Measurable v := (measurable_greedyPrefix start n).comp hc
  have hX : Measurable X := hv.prodMk (measurable_greedyPath_eval hc measurable_const (n + 1))
  have hY : Measurable Y := (hv.comp measurable_fst).prodMk
    ((measurable_prefixNextPoint n).comp ((hv.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  have hG : Measurable G :=
    (ENNReal.measurable_ofReal.comp (p.measurable_markedStepTilt law q n)).indicator
      (hP.preimage measurable_fst)
  have hsection (ω : Ω) : ∫⁻ η, G (Y (ω, η)) ∂μ ≤ P.indicator (fun _ => 1) (v ω) := by
    by_cases hω : v ω ∈ P
    · simpa only [G, Y, indicator_of_mem, mem_preimage, hω, Prod.fst] using
        p.fixed_prefix_marked_exponential hProcess hc hd law q n (v ω)
    · simp [G, Y, hω]
  calc
    _ = ∫⁻ ω, G (X ω) ∂μ := by
      rw [← lintegral_indicator (hP.preimage hv)]
      apply lintegral_congr
      intro ω
      by_cases hω : v ω ∈ P <;> simp [G, X, v, Set.indicator_apply, hω] at *
    _ = ∫⁻ vz, G vz ∂μ.map X := (lintegral_map hG hX).symm
    _ = ∫⁻ vz, G vz ∂(μ.prod μ).map Y := by
      rw [hProcess.next_point_joint_law_of_measurable hc hd start n]
    _ = ∫⁻ pair, G (Y pair) ∂μ.prod μ := lintegral_map hG hY
    _ = ∫⁻ ω, ∫⁻ η, G (Y (ω, η)) ∂μ ∂μ := lintegral_prod _ (hG.comp hY).aemeasurable
    _ ≤ ∫⁻ ω, P.indicator (fun _ => 1) (v ω) ∂μ := lintegral_mono hsection
    _ = μ ((fun ω => greedyPrefix start n (config ω)) ⁻¹' P) := by
      have he : (fun ω => P.indicator (fun _ => (1 : ℝ≥0∞)) (v ω)) =
          (v ⁻¹' P).indicator (fun _ => 1) := by
        funext ω
        by_cases hω : v ω ∈ P <;> simp [hω]
      rw [he, lintegral_indicator_const (hP.preimage hv), one_mul]

/-- Completion discharges configuration measurability from the original count
laws. The right side is the original event probability, unchanged by completion. -/
theorem conditional_marked_exponential
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (p : Parameters d)
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (law : FreshLaw d) (q : ℝ≥0∞) (start : Space d) (n : ℕ)
    {B : Set Ω} (hB : MeasurableSet[greedyPrefixInformation config start n] B) :
    ∫⁻ ω : NullMeasurableSpace Ω μ in B, ENNReal.ofReal (p.markedStepTilt law q n
      (greedyPrefix start n (config ω)) (greedyPath (config ω).1 start (n + 1))) ∂μ.completion ≤ μ B :=
  p.conditional_marked_exponential_of_measurable hProcess.completion
    hProcess.configuration_measurable_completion hd law q start n hB

end Parameters
end Capacity
