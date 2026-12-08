import Capacity.CandidateExitCharging
import Capacity.RobustCommonRoute

/-! The common robust route produces many distinct candidate times. Integrating
the pathwise count uses the actual Poisson starting point law, and the resulting
charge sum pays each deterministic-split error once, independently of the number
of buffered levels and cells. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Parameters

def bufferedRouteTimes {d : ℕ} (p : Parameters d) : Finset ℕ :=
  Finset.Ioc ⌊p.L ^ (1 / 3 : ℝ)⌋₊ p.localExitTime

def robustBufferedRoute {d : ℕ} (p : Parameters d) (A : Set (Space d)) : Set (Path d) :=
  p.robustBufferedExitControl A ⌊3 * p.R ^ 2⌋₊ ∩
    commonCleanerRoute p.x p.r p.R p.localExitTime ⌊2 * p.R ^ 2⌋₊

theorem measurableSet_bufferedExitControl {d : ℕ} (p : Parameters d)
    (A : Set (Space d)) (J : ℕ) : MeasurableSet (p.bufferedExitControl A J) := by
  unfold bufferedExitControl
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_lt measurable_const
    (measurable_lastExitWithin isClosed_cthickening.measurableSet J)).inter ?_
  refine (measurableSet_le (measurable_lastExitWithin isClosed_cthickening.measurableSet J)
    measurable_const).inter ?_
  refine (MeasurableSet.iInter fun n : ℕ => MeasurableSet.iInter
    fun _ : n < ⌊p.r ^ 2 / 2⌋₊ => measurableSet_le
      ((measurable_pi_apply n).dist (measurable_pi_apply (n + 1))) measurable_const).inter ?_
  exact MeasurableSet.iInter fun k : ℕ => MeasurableSet.iInter fun _ : k ≤ p.localExitTime =>
    measurableSet_ball.preimage (measurable_pi_apply k)

theorem measurableSet_robustBufferedRoute {d : ℕ} (p : Parameters d)
    (A : Set (Space d)) : MeasurableSet (p.robustBufferedRoute A) :=
  ((p.measurableSet_bufferedExitControl A _).inter
    (p.bufferedClearanceFailure_measurable A).compl).inter
      (measurableSet_commonCleanerRoute _ _ _ _ _)

theorem bufferedRoute_horizon_lower {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    ⌊p.r ^ 2 / 2⌋₊ ≤ ⌊3 * p.R ^ 2⌋₊ := by
  have hr : 0 ≤ p.r := zero_le_one.trans (p.admissible_scale_bounds hp).1
  have hrR : p.r ≤ p.R := hp.2.2.2.1.trans
    (div_le_self (by unfold R; positivity) (by exact_mod_cast (show 1 ≤ d by have := hp.1; omega)))
  apply Nat.floor_mono
  nlinarith [pow_le_pow_left₀ hr hrR 2]

theorem bufferedRouteExit_count {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    (v : Path d) (A : Set (Space d)) (hstart : v 0 ∈ A)
    (hv : v ∈ p.robustBufferedRoute A) :
    p.bufferedExitCount ≤ (p.bufferedRouteTimes.filter fun t => v ∈ p.bufferedRouteExit A t).card := by
  let f := fun j : Fin p.bufferedExitCount =>
    lastExitWithin v (cthickening (p.bufferedExitLevel j) A) ⌊3 * p.R ^ 2⌋₊
  have hinj : Function.Injective f :=
    (p.bufferedExitControl_strictMono hp hd ha v A hstart (p.bufferedRoute_horizon_lower hp) hv.1.1).injective
  have hsub : Finset.univ.image f ⊆
      p.bufferedRouteTimes.filter (fun t => v ∈ p.bufferedRouteExit A t) := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hc, hcL⟩ := p.bufferedExitLevel_bounds hp hd ha j.isLt
    obtain ⟨hlo, hhi, hann, hlocal, _⟩ := p.bufferedExitControl_level hp ha v A hstart
      (p.bufferedRoute_horizon_lower hp) hv.1.1 hc hcL
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩,
      hann, hlocal, hv.1.2, hv.2, j, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hcard
  simpa using hcard

theorem poisson_bufferedRouteExit_count_measure
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) (start : Space d)
    (A : Set (Space d)) (hstart : start ∈ A) :
    (p.bufferedExitCount : ℝ≥0∞) * poissonGreedyLaw μ config start (p.robustBufferedRoute A) ≤
      ∑ t ∈ p.bufferedRouteTimes, poissonGreedyLaw μ config start (p.bufferedRouteExit A t) := by
  let ν := poissonGreedyLaw μ config start
  let G := p.robustBufferedRoute A
  let F := fun t => (p.bufferedRouteExit A t).indicator (fun _ => (1 : ℝ≥0∞))
  have hG : MeasurableSet G := p.measurableSet_robustBufferedRoute A
  have hF (t : ℕ) : Measurable (F t) :=
    measurable_const.indicator (p.measurableSet_bufferedRouteExit A t)
  have hzero : ∀ᵐ v ∂ν, v 0 = start := by
    apply ((hProcess.greedyPath_hasLaw start).ae_iff
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const))).mp
    exact Filter.Eventually.of_forall fun ω => greedyPath_zero _ _
  have hpoint : ∀ᵐ v ∂ν, G.indicator (fun _ => (p.bufferedExitCount : ℝ≥0∞)) v ≤
      ∑ t ∈ p.bufferedRouteTimes, F t v := by
    filter_upwards [hzero] with v hz
    by_cases hv : v ∈ G
    · rw [Set.indicator_of_mem hv]
      have hcount := p.bufferedRouteExit_count hp hd ha v A (hz ▸ hstart) hv
      have he : (∑ t ∈ p.bufferedRouteTimes, F t v) =
          ((p.bufferedRouteTimes.filter fun t => v ∈ p.bufferedRouteExit A t).card : ℝ≥0∞) := by
        simp only [F, Set.indicator_apply]
        exact Finset.sum_boole _ _
      rw [he]
      exact_mod_cast hcount
    · simp only [Set.indicator_of_notMem hv]
      exact bot_le
  calc
    _ = ∫⁻ v, G.indicator (fun _ => (p.bufferedExitCount : ℝ≥0∞)) v ∂ν :=
      (lintegral_indicator_const hG _).symm
    _ ≤ ∫⁻ v, ∑ t ∈ p.bufferedRouteTimes, F t v ∂ν := lintegral_mono_ae hpoint
    _ = _ := by
      rw [lintegral_finsetSum _ (fun t _ => hF t)]
      apply Finset.sum_congr rfl
      intro t _
      exact lintegral_indicator_one (p.measurableSet_bufferedRouteExit A t)

theorem poisson_buffered_route_charge_sum
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    {Cc cc C : ℝ}
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (hC : 0 ≤ C) (hH1 : H1 (poissonGreedyLaw μ config) p.T C)
    (start : Space d) (A : Set (Space d)) (hstart : start ∈ A)
    (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) :
    (p.bufferedExitCount : ℝ≥0∞) * poissonGreedyLaw μ config start (p.robustBufferedRoute A) ≤
      (∑ t ∈ p.bufferedRouteTimes,
        ∑ k ∈ (p.annular_cells_finite (p.delta_pos_of_admissible hp) A).toFinset,
          p.escapeWeight (poissonGreedyLaw μ config) A k *
            poissonGreedyLaw μ config start {v | v t ∈ p.cell k}) +
      (∑ t ∈ p.bufferedRouteTimes, ENNReal.ofReal (Cc * Real.exp (-cc * Real.log (t : ℝ) ^ 2))) +
      (p.bufferedRouteTimes.card : ℝ≥0∞) * ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 8)) := by
  apply (p.poisson_bufferedRouteExit_count_measure hProcess hp hd ha start A hstart).trans
  calc
    _ ≤ ∑ t ∈ p.bufferedRouteTimes,
        ((∑ k ∈ (p.annular_cells_finite (p.delta_pos_of_admissible hp) A).toFinset,
          p.escapeWeight (poissonGreedyLaw μ config) A k *
            poissonGreedyLaw μ config start {v | v t ∈ p.cell k}) +
          ENNReal.ofReal (Cc * Real.exp (-cc * Real.log (t : ℝ) ^ 2)) +
          ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 8))) := by
      apply Finset.sum_le_sum
      intro t ht
      have htime := Finset.mem_Ioc.mp ht
      exact p.poisson_buffered_route_exit_charge hProcess hp hd ha hscale hConcat hC hH1
        start A hA hn (by omega) htime.2
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

end Capacity.Parameters
