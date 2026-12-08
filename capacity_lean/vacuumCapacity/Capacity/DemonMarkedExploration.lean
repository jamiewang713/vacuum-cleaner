import Capacity.PoissonFirstSearchMarked
import Capacity.DemonSearchFrequency

/-! Conditional marked-volume control for every demon search, with the
complete retained history and an arbitrary fixed measurable target region.
The search center may be outside the protected domain. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical
namespace Capacity
namespace Demon

variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def regionalFreshVolume (π : Policy d D E) (M : Set (Space d)) (n : ℕ)
    (o : E × Record d) (z : Space d) : ℝ :=
  (volume ((ball (center π n o.1 o.2) (dist (center π n o.1 o.2) z) \
    closure (history o.2 n)) ∩ M)).toReal

def regionalStepTilt (π : Policy d D E) (M : Set (Space d)) (n : ℕ)
    (o : E × Record d) (z : Space d) : ℝ :=
  Real.exp (regionalFreshVolume π M n o z / 2) * (if z ∈ M then (1 / 2 : ℝ) else 1)

theorem measurable_regionalFreshVolume (π : Policy d D E) (hD : MeasurableSet D)
    {M : Set (Space d)} (hM : MeasurableSet M) (n : ℕ) :
    Measurable (fun p : (E × Record d) × Space d => regionalFreshVolume π M n p.1 p.2) := by
  have hc : Measurable (fun p : ((E × Record d) × Space d) × Space d =>
      center π n p.1.1.1 p.1.1.2) :=
    (measurable_center π hD n).comp (measurable_fst.comp measurable_fst)
  have hz : Measurable (fun p : ((E × Record d) × Space d) × Space d => p.1.2) := by fun_prop
  have hb := measurableSet_lt (measurable_snd.dist hc) (hc.dist hz)
  have hh : MeasurableSet {p : ((E × Record d) × Space d) × Space d |
      p.2 ∈ closure (history p.1.1.2 n)} :=
    (measurableSet_mem_closure_history n).preimage
      (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_measure_prodMk_left ((hb.diff hh).inter
    (hM.preimage measurable_snd))).ennreal_toReal

theorem measurable_regionalStepTilt (π : Policy d D E) (hD : MeasurableSet D)
    {M : Set (Space d)} (hM : MeasurableSet M) (n : ℕ) :
    Measurable (fun p : (E × Record d) × Space d => regionalStepTilt π M n p.1 p.2) :=
  (Real.measurable_exp.comp ((measurable_regionalFreshVolume π hD hM n).div_const 2)).mul
    (Measurable.ite (hM.preimage measurable_snd) measurable_const measurable_const)

def exteriorSearchPoint (π : Policy d D E) (n : ℕ)
    (q : (E × Record d) × Configuration d) : Space d :=
  nearestUnvisited q.2.1 (center π n q.1.1 q.1.2) ∅

theorem measurable_exteriorSearchPoint (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (exteriorSearchPoint π n) :=
  measurable_nearestUnvisited measurable_snd ((measurable_center π hD n).comp measurable_fst)
    (by simp only [Finset.notMem_empty, Set.setOf_false]; exact MeasurableSet.empty)

end Demon

set_option maxHeartbeats 800000 in
/-- Event form of E[exp(Delta regional volume / 2) 2^(-discovery mark) | past] <= 1.
No restriction on the number of exterior searches is needed. -/
theorem UnitPoissonCountLaw.demon_conditional_marked_exponential
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) {M : Set (Space d)} (hM : MeasurableSet M) (n : ℕ)
    {B : Set (E × Ω)} (hB : MeasurableSet[Demon.processInformation config π start n] B) :
    ∫⁻ p in B, ENNReal.ofReal (Demon.regionalStepTilt π M n
      (Demon.observation config π start n p)
      (Demon.path (config p.2).1 π p.1 start (n + 1))) ∂ν.prod μ ≤ (ν.prod μ) B := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  obtain ⟨P, hP, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  let X := fun p : E × Ω => (o p, Demon.exteriorConfiguration n (o p).2 (config p.2))
  let Y := fun p : (E × Ω) × Ω => (o p.1, Demon.exteriorConfiguration n (o p.1).2 (config p.2))
  have hX : Measurable X := ho.prodMk ((Demon.measurable_exteriorConfiguration n).comp
    ((measurable_snd.comp ho).prodMk (hc.comp measurable_snd)))
  have hY : Measurable Y := (ho.comp measurable_fst).prodMk
    ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp (ho.comp measurable_fst)).prodMk (hc.comp measurable_snd)))
  let G : (E × Demon.Record d) × Configuration d → ℝ≥0∞ :=
    (Prod.fst ⁻¹' P).indicator (fun q => ENNReal.ofReal
      (Demon.regionalStepTilt π M n q.1 (Demon.exteriorSearchPoint π n q)))
  have hG : Measurable G := (((Demon.measurable_regionalStepTilt π hD hM n).comp
    (measurable_fst.prodMk (Demon.measurable_exteriorSearchPoint π hD n))).ennreal_ofReal).indicator
      (hP.preimage measurable_fst)
  have hnext : ∀ᵐ p ∂ν.prod μ, Demon.exteriorSearchPoint π n (X p) =
      Demon.path (config p.2).1 π p.1 start (n + 1) := by
    filter_upwards [hProcess.demon_fresh_closed_configuration_eq_ae hc hd ν π hD start] with p hp
    have hh : Demon.history (o p).2 n = Demon.swept (config p.2).1 π p.1 start n :=
      Demon.history_observed n _
    have hcenter : Demon.center π n (o p).1 (o p).2 =
        Demon.center π n p.1 (Demon.record (config p.2).1 π p.1 start n) := by
      simp only [o, Demon.observation, Demon.observedRecord, Demon.center_observed]
    change nearestUnvisited ((config p.2).1 \ closure (Demon.history (o p).2 n))
      (Demon.center π n (o p).1 (o p).2) ∅ = _
    rw [hh, hp n, hcenter, Demon.path_succ]
    rfl
  have hsection (p : E × Ω) : ∫⁻ η, G (Y (p, η)) ∂μ ≤ P.indicator (fun _ => 1) (o p) := by
    by_cases hp : o p ∈ P
    · have hi := hProcess.first_search_marked_exponential_of_measurable hc hd
        (closure (Demon.history (o p).2 n)) isClosed_closure.measurableSet
        (Demon.history_bounded (o p).2 n).closure (Demon.center π n (o p).1 (o p).2) hM
      have he (η : Ω) : G (Y (p, η)) = ENNReal.ofReal
          (firstPointMarkedTilt (closure (Demon.history (o p).2 n)) M
            (Demon.center π n (o p).1 (o p).2)
            (nearestUnvisited ((config η).1 \ closure (Demon.history (o p).2 n))
              (Demon.center π n (o p).1 (o p).2) ∅)) := by
        dsimp only [G]
        rw [indicator_of_mem (show Y (p, η) ∈ Prod.fst ⁻¹' P from hp)]
        rfl
      simp_rw [he]
      rw [indicator_of_mem hp]
      exact hi
    · simp [G, Y, hp]
  calc
    _ = ∫⁻ p, G (X p) ∂ν.prod μ := by
      rw [← lintegral_indicator (hP.preimage ho)]
      apply lintegral_congr_ae
      filter_upwards [hnext] with p hp
      change ((o ⁻¹' P).indicator (fun q => ENNReal.ofReal (Demon.regionalStepTilt π M n (o q)
        (Demon.path (config q.2).1 π q.1 start (n + 1))))) p = G (X p)
      by_cases hm : o p ∈ P
      · dsimp only [G]
        rw [indicator_of_mem (show p ∈ o ⁻¹' P from hm),
          indicator_of_mem (show X p ∈ Prod.fst ⁻¹' P from hm), hp]
      · dsimp only [G]
        rw [indicator_of_notMem (show p ∉ o ⁻¹' P from hm),
          indicator_of_notMem (show X p ∉ Prod.fst ⁻¹' P from hm)]
    _ = ∫⁻ q, G q ∂(ν.prod μ).map X := (lintegral_map hG hX).symm
    _ = ∫⁻ q, G q ∂((ν.prod μ).prod μ).map Y := by
      rw [hProcess.demon_open_exterior_joint_law hc hd ν π hD start n]
    _ = ∫⁻ p, G (Y p) ∂(ν.prod μ).prod μ := lintegral_map hG hY
    _ = ∫⁻ p, (∫⁻ η, G (Y (p, η)) ∂μ) ∂ν.prod μ :=
      lintegral_prod _ (hG.comp hY).aemeasurable
    _ ≤ ∫⁻ p, P.indicator (fun _ => 1) (o p) ∂ν.prod μ := lintegral_mono hsection
    _ = _ := by rw [lintegral_indicator_const_comp ho hP, one_mul]

end Capacity
