import Paper62.RelaxedRestart
import Capacity.DemonPrefixBound

/-! Stopping-time retries at simultaneous relaxed times in the two ordinary walks. -/
noncomputable section
open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def pairedRelaxedTime (cfg : Ω → Configuration d) (n m : ℕ) (s₀ : ℝ) (t : ℕ) :
    Set (Demon.PairSample d Unit Unit Ω) :=
  {p | let π := Demon.stay (univ : Set (Space d)) Unit
       let o := noiseRun (Demon.pairSearchSample cfg π n π m) p.1 p.2 t
       relaxedFreeRecord o.1.2 (n+t) s₀ ∧ relaxedFreeRecord o.2.2 (m+t) s₀}

theorem pairedRelaxedTime_measurable_past {cfg : Ω → Configuration d} (hc : Measurable cfg)
    (n m : ℕ) (s₀ : ℝ) (default : Ω) (t : ℕ) :
    MeasurableSet[noiseFiltration t] (pairedRelaxedTime cfg n m s₀ t) := by
  let π := Demon.stay (univ : Set (Space d)) Unit
  have run := noiseRun_measurable_past (Demon.pairSearchSample cfg π n π m)
    (Demon.measurable_pairSearchSample hc π MeasurableSet.univ n π MeasurableSet.univ m) default t
  exact ((measurableSet_relaxedFreeRecord (n+t) s₀).preimage
    (measurable_snd.comp (measurable_fst.comp run))).inter
    ((measurableSet_relaxedFreeRecord (m+t) s₀).preimage (measurable_snd.comp (measurable_snd.comp run)))

theorem relaxed_attempt_isStoppingTime {cfg : Ω → Configuration d} (hc : Measurable cfg)
    (n m : ℕ) (s₀ : ℝ) (default : Ω) (start : Demon.PairSample d Unit Unit Ω → ℕ∞)
    (hs : IsStoppingTime noiseFiltration start) (K : ℕ) :
    let π := Demon.stay (univ : Set (Space d)) Unit
    IsStoppingTime noiseFiltration (Demon.pairCouplingAttemptTime cfg π n π m (pairedRelaxedTime cfg n m s₀) start K) := by
  intro π
  exact Demon.pairCouplingAttemptTime_isStoppingTime hc π MeasurableSet.univ n π MeasurableSet.univ m default
    _ (pairedRelaxedTime_measurable_past hc n m s₀ default) start hs K

private theorem pair_error_le_quarter {μ : Measure Ω} {cfg : Ω → Configuration d} (n m M : ℕ) (s₀ : ℝ)
    (bound : ∀ r k, relaxedFreeRecord r k s₀ →
      poissonGreedyLaw μ cfg 0 {Y | (r,Y) ∈ Demon.couplingFailureTest univ k M} ≤ ENNReal.ofReal (1/8))
    (t : ℕ) (p : Demon.PairSample d Unit Unit Ω) (good : p ∈ pairedRelaxedTime cfg n m s₀ t) :
    let π := Demon.stay (univ : Set (Space d)) Unit
    Demon.pairFailureProbability μ cfg univ (n+t) univ (m+t) M
      (noiseRun (Demon.pairSearchSample cfg π n π m) p.1 p.2 t) ≤ 1/4 := by
  apply (add_le_add (bound _ _ good.1) (bound _ _ good.2)).trans
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1/8+1/8:ℝ)=1/4 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Reaching the next trial after K failed trials has probability at most (1/4)^K.
The initial pair can have any joint law, and each trial uses the common future stream. -/
theorem relaxed_retry_count.{u} {h : ℝ} (hh : 0 < h) (gap : 6*h < Real.log 1.02) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ (n m M : ℕ),
      (∀ j ∈ Finset.Ioc (d^100) M, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      ∀ (σ : Measure ((Unit × Demon.Record d) × (Unit × Demon.Record d))) [IsProbabilityMeasure σ]
        (start : Demon.PairSample d Unit Unit Ω → ℕ∞), IsStoppingTime noiseFiltration start → ∀ K : ℕ,
      let π := Demon.stay (univ : Set (Space d)) Unit
      (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
        {p | Demon.pairCouplingAttemptTime cfg π n π m (pairedRelaxedTime cfg n m (Real.exp (h*d))) start K p ≤ M} ≤ (1/4)^K := by
  filter_upwards [relaxed_record_failure.{u} hh gap (by norm_num : (0:ℝ)<1/8),eventually_ge_atTop 1] with d run hd
  intro Ω _ μ _ cfg hp hc n m M prior σ _ start hs K π
  let s₀ := Real.exp (h*d)
  apply hp.demon_attempt_count_le hc hd π MeasurableSet.univ n π MeasurableSet.univ m M σ
    (pairedRelaxedTime cfg n m s₀)
    (pairedRelaxedTime_measurable_past hc n m s₀ (nonempty_of_isProbabilityMeasure μ).some) start hs
  intro t p _ good
  exact pair_error_le_quarter n m M s₀ (fun r k ready => run hp r k M ready prior) t p good

/-- The finite-horizon maximal join reduces to the two actual exceptional events
for the paired histories, an empty relaxation window and an oversized jump. -/
theorem relaxed_prefix_discrepancy.{u} {h : ℝ} (hh : 0 < h) (gap : 6*h < Real.log 1.02) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      ∀ (w : Space d) (n M L K : ℕ) (J : ℝ), 0 ≤ J →
      (∀ j ∈ Finset.Ioc (d^100) M, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      let π := Demon.stay (univ : Set (Space d)) Unit
      let P := (Demon.cleanerSavedPairLaw μ cfg univ w n).prod (Measure.infinitePi (fun _ : ℕ => μ))
      Demon.cleanerPrefixCoupling μ cfg univ w n
        (prefixDiscrepancy n (n+M) (fun _ => 2*J*(K+1)*(L+1))) ≤
        (1/4)^K + P {p | ¬ HasGoodWindows (pairedRelaxedTime cfg n 0 (Real.exp (h*d))) L M p} +
          P {p | ¬ Demon.pairJumpBound cfg π n π 0 M J p} := by
  filter_upwards [relaxed_record_failure.{u} hh gap (by norm_num : (0:ℝ)<1/8),eventually_ge_atTop 1] with d run hd
  intro Ω _ μ _ cfg hp hc w n M L K J hJ prior π P
  let s₀ := Real.exp (h*d)
  apply hp.demon_cleanerPrefixCoupling_error_le hc hd MeasurableSet.univ w n M L
    (pairedRelaxedTime cfg n 0 s₀)
    (pairedRelaxedTime_measurable_past hc n 0 s₀ (nonempty_of_isProbabilityMeasure μ).some) (1/4) _ J hJ K
  intro t p _ good
  exact pair_error_le_quarter n 0 M s₀ (fun r k ready => run hp r k M ready prior) t p good

end Capacity.Paper62
