import Capacity.PoissonErasedOccupancy
import Capacity.DemonRadialWindows
import Capacity.DemonInitialDensity

/-! Conditional short-window jump control using the old swept history.
Fresh Poisson counts are sampled outside that history only in an equivalent
conditional law. The actual cleaner still uses its single fixed PPP. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

def WindowJumpGood {d : ℕ} (r : Record d) (n L : ℕ) (J a : ℝ) : Prop :=
  ENNReal.ofReal a + volume (closure (history r n) ∩ ball (r.2 n) (((L : ℝ) + 2) * J)) ≤
    volume (ball (0 : Space d) (J / 2))

theorem measurableSet_windowJumpGood {d : ℕ} (n L : ℕ) (J a : ℝ) :
    MeasurableSet {r : Record d | WindowJumpGood r n L J a} := by
  unfold WindowJumpGood
  simp only [inter_comm (closure _)]
  exact measurableSet_le
    (measurable_const.add (measurable_local_closed_history_volume n (((L : ℝ) + 2) * J)))
    measurable_const

theorem windowJumpGood_observed_iff {d : ℕ} (r : Record d) (n L : ℕ) (J a : ℝ) :
    WindowJumpGood (observed n r) n L J a ↔ WindowJumpGood r n L J a := by
  simp only [WindowJumpGood, history_observed, observed_endpoint]

theorem RadialHistoryGeometry.windowJumpGood {d n N L : ℕ} {r : Record d}
    {ρ M J a : ℝ} {v V : ℝ≥0∞} (h : RadialHistoryGeometry r n N ρ M v V)
    (hscale : (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ ((L : ℝ) + 2) * J)
    (hvolume : ENNReal.ofReal a + ENNReal.ofReal (M * (((L : ℝ) + 2) * J) ^ ((d : ℝ) / 2)) ≤
      volume (ball (0 : Space d) (J / 2))) : WindowJumpGood r n L J a := by
  apply (add_le_add le_rfl _).trans hvolume
  exact (measure_mono (inter_subset_inter_left _ (closure_subset_cthickening _ _))).trans
    (h.growth _ hscale)

theorem exterior_greedy_suffix_stay {d : ℕ} {E : Type*} [MeasurableSpace E]
    {D : Set (Space d)} (q : Configuration d) (hi : q.1.Infinite)
    (e : E) (start : Space d) (n : ℕ)
    (hb : q.1 \ closure (swept q.1 (stay D E) e start n) =
      q.1 \ swept q.1 (stay D E) e start n) :
    greedyPath (exteriorConfiguration n (observedRecord (stay D E) e start n q) q).1
      ((observedRecord (stay D E) e start n q).2 n) =
        fun k => greedyPath q.1 start (n + k) := by
  have hh : history (observedRecord (stay D E) e start n q) n = sweptHistory q.1 start n := by
    rw [observedRecord, history_observed]
    exact (stay_eq_greedy q.2 hi e start n).2.trans (pathHistory_greedyPath q.1 start n)
  have hx : (observedRecord (stay D E) e start n q).2 n = greedyPath q.1 start n := by
    simpa only [observedRecord, observed_endpoint, path] using
      (stay_eq_greedy (D := D) q.2 hi e start n).1
  have hrem : (exteriorConfiguration n (observedRecord (stay D E) e start n q) q).1 =
      q.1 \ sweptHistory q.1 start n := by
    change q.1 ∩ (closure (history (observedRecord (stay D E) e start n q) n))ᶜ = _
    rw [hh]
    have hs := (stay_eq_greedy (D := D) q.2 hi e start n).2.trans (pathHistory_greedyPath q.1 start n)
    rw [hs] at hb
    exact hb
  rw [hrem, hx]
  funext k
  exact greedyPath_restart_outside_history q.2 hi start n k

end Demon

set_option maxHeartbeats 700000 in
theorem UnitPoissonCountLaw.stay_good_window_jump_past_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν] {D : Set (Space d)} (hD : MeasurableSet D)
    (start : Space d) (n L : ℕ) {J a : ℝ} (hJ : 0 < J)
    {P : Set (E × Demon.Record d)} (hP : MeasurableSet P)
    (hmass : ∀ o ∈ P, Demon.WindowJumpGood o.2 n L J a) :
    (ν.prod μ) {p | Demon.observation config (Demon.stay D E) start n p ∈ P ∧
      (fun k => greedyPath (config p.2).1 start (n + k)) ∈ finiteJumpEvent L J} ≤
      (ν.prod μ) {p | Demon.observation config (Demon.stay D E) start n p ∈ P} *
        erasedOccupancyError d L a := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let π := Demon.stay D E
  let Q := ν.prod μ
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  let X := fun p : E × Ω => (o p, Demon.exteriorConfiguration n (o p).2 (config p.2))
  let Y := fun p : (E × Ω) × Ω => (o p.1, Demon.exteriorConfiguration n (o p.1).2 (config p.2))
  have hX : Measurable X := ho.prodMk ((Demon.measurable_exteriorConfiguration n).comp
    ((measurable_snd.comp ho).prodMk (hc.comp measurable_snd)))
  have hY : Measurable Y := (ho.comp measurable_fst).prodMk
    ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp (ho.comp measurable_fst)).prodMk (hc.comp measurable_snd)))
  let A : Set ((E × Demon.Record d) × Configuration d) :=
    {p | p.1 ∈ P ∧ greedyPath p.2.1 (p.1.2.2 n) ∈ finiteJumpEvent L J}
  have hA : MeasurableSet A := (hP.preimage measurable_fst).inter
    ((measurableSet_finiteJumpEvent L J).preimage (measurable_greedyPath measurable_snd
      (((measurable_pi_apply n).comp measurable_snd).comp (measurable_snd.comp measurable_fst))))
  have hi : ∀ᵐ p : E × Ω ∂Q, (config p.2).1.Infinite :=
    Measure.quasiMeasurePreserving_snd.ae (hProcess.ae_infinite hd)
  have hevent : {p : E × Ω | o p ∈ P ∧
      (fun k => greedyPath (config p.2).1 start (n + k)) ∈ finiteJumpEvent L J} =ᵐ[Q] X ⁻¹' A := by
    filter_upwards [hi, hProcess.demon_fresh_closed_configuration_eq_ae hc hd ν π hD start]
      with p hp hb
    apply propext
    change (o p ∈ P ∧ _) ↔ (o p ∈ P ∧ _)
    have hh := Demon.exterior_greedy_suffix_stay (config p.2) hp p.1 start n (hb n)
    change greedyPath (X p).2.1 ((X p).1.2.2 n) = _ at hh
    rw [hh]
  have hinner (p : E × Ω) : μ {η | Y (p, η) ∈ A} ≤
      P.indicator (fun _ => erasedOccupancyError d L a) (o p) := by
    by_cases hp : o p ∈ P
    · rw [indicator_of_mem hp]
      have h := hProcess.erased_finite_jump_le_local_mass hd
        isClosed_closure.measurableSet (Demon.history_bounded (o p).2 n).closure
        ((o p).2.2 n) L hJ (hmass (o p) hp)
      simpa only [Y, A, mem_ofPred_eq, hp, true_and, Demon.exteriorConfiguration,
        restrictConfiguration, ← Set.sdiff_eq] using h
    · have hempty : {η | Y (p, η) ∈ A} = ∅ := by
        ext η
        change (o p ∈ P ∧ _) ↔ False
        simp only [hp, false_and]
      rw [hempty, measure_empty, indicator_of_notMem hp]
  calc
    _ = Q (X ⁻¹' A) := measure_congr hevent
    _ = (Q.map X) A := (Measure.map_apply hX hA).symm
    _ = ((Q.prod μ).map Y) A := by
      rw [hProcess.demon_open_exterior_joint_law hc hd ν π hD start n]
    _ = (Q.prod μ) (Y ⁻¹' A) := Measure.map_apply hY hA
    _ = ∫⁻ p, μ {η | Y (p, η) ∈ A} ∂Q := Measure.prod_apply (hA.preimage hY)
    _ ≤ ∫⁻ p, P.indicator (fun _ => erasedOccupancyError d L a) (o p) ∂Q := lintegral_mono hinner
    _ = _ := by rw [lintegral_indicator_const_comp ho hP, mul_comm]; rfl

end Capacity
