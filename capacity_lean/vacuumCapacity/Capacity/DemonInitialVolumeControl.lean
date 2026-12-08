import Capacity.DemonLocalHistoryVolume
import Capacity.DemonConcentrationScale

/-! Both short-time volume conditions hold simultaneously along the initial
finite cleaner trajectory, outside one explicit jump-cap error. The local
history-count bounds also feed directly into the full-history return estimate.
Long-time density and the thickened-growth condition are separate tasks. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem UnitPoissonCountLaw.demon_early_history_le_center_counts
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (r : Demon.Record d) (n : ℕ) {N : ℕ} {ρ η : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hη : 0 < η)
    (hcap : ∀ i < n, dist (r.1 i) (r.2 (i + 1)) ≤ ρ)
    (hout : ∀ i < n, dist (r.1 i) (r.2 (i + 1)) ≤ dist (r.2 n) (r.1 i)) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n N} ≤
      (Demon.nearSearchCenters r n (r.2 n) (2 * ρ)).card *
        (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)) +
      (N - 1 : ℕ) * referenceVolumeError d η
        ((Demon.nearSearchCenters r n (r.2 n) ((N : ℝ) * ρ + ρ)).card *
          volume (ball (0 : Space d) ρ)) + finiteComparisonError d N ρ :=
  hProcess.demon_early_concentration_le_of_volumes hd r n hN hρ hη
    (Demon.closed_history_local_overlap_le hd r n (r.2 n) hρ hcap hout)
    (Demon.closed_history_local_volume_le hd r n (r.2 n) ((N : ℝ) * ρ) ρ hcap)

def initialVolumeFailure {d : ℕ} (m N : ℕ) (ρ : ℝ) (v V : ℝ≥0∞) : Set (Path d) :=
  {w | ∃ n ≤ m, ¬ (volume (ball (w n) ρ ∩ closure (pathHistory w n)) ≤ v ∧
    volume (ball (w n) ((N : ℝ) * ρ) ∩ closure (pathHistory w n)) ≤ V)}

theorem measurableSet_initialVolumeFailure {d : ℕ} (m N : ℕ) (ρ : ℝ) (v V : ℝ≥0∞) :
    MeasurableSet (initialVolumeFailure (d := d) m N ρ v V) := by
  have hv (n : ℕ) (L : ℝ) : Measurable (fun w : Path d =>
      volume (ball (w n) L ∩ closure (pathHistory w n))) := by
    simpa only [Function.comp_def, id_eq, Demon.history_diagonal] using
      (Demon.measurable_local_closed_history_volume n L).comp (measurable_id.prodMk measurable_id)
  unfold initialVolumeFailure
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : n ≤ m
  · simp only [hn, true_and]
    exact ((measurableSet_le (hv n ρ) measurable_const).inter
      (measurableSet_le (hv n ((N : ℝ) * ρ)) measurable_const)).compl
  · simp only [hn, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

theorem greedy_initial_volumes_of_step_cap {d : ℕ} (hd : 0 < d) {S : Set (Space d)}
    (hl : LocallyFiniteConfiguration S) (hi : S.Infinite) (start : Space d)
    (m N : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hcap : ∀ i < m, dist (greedyPath S start i) (greedyPath S start (i + 1)) ≤ ρ) :
    greedyPath S start ∉ initialVolumeFailure m N ρ
      ((m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)))
      ((m : ℝ≥0∞) * volume (ball (0 : Space d) ρ)) := by
  rintro ⟨n, hn, hbad⟩
  apply hbad
  have hnm : (n : ℝ≥0∞) ≤ m := by exact_mod_cast hn
  have hcapn : ∀ i < n, dist (greedyPath S start i) (greedyPath S start (i + 1)) ≤ ρ :=
    fun i hi => hcap i (lt_of_lt_of_le hi hn)
  constructor
  · rw [pathHistory_greedyPath]
    exact (greedy_closed_history_overlap hd hl hi start n hρ hcapn).trans (mul_le_mul' hnm le_rfl)
  · have h := Demon.closed_history_local_volume_le hd
      (greedyPath S start, greedyPath S start) n (greedyPath S start n) ((N : ℝ) * ρ) ρ hcapn
    rw [Demon.history_diagonal] at h
    apply h.trans
    apply mul_le_mul' _ le_rfl
    exact_mod_cast (Demon.nearSearchCenters_card_le
      (greedyPath S start, greedyPath S start) n (greedyPath S start n) ((N : ℝ) * ρ + ρ)).trans hn

/-- The event covers every saved time through m; the jump error is paid once,
with no additional union-bound factor m. The larger test radius is arbitrary. -/
theorem UnitPoissonCountLaw.initial_volume_failure_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d)
    (m N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    poissonGreedyLaw μ config start (initialVolumeFailure m N ρ
      ((m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)))
      ((m : ℝ≥0∞) * volume (ball (0 : Space d) ρ))) ≤ finiteComparisonError d m ρ := by
  let F := initialVolumeFailure (d := d) m N ρ
    ((m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)))
    ((m : ℝ≥0∞) * volume (ball (0 : Space d) ρ))
  have hF : MeasurableSet F := measurableSet_initialVolumeFailure m N ρ _ _
  have hsub : ∀ᵐ ω ∂μ, greedyPath (config ω).1 start ∈ F →
      greedyPath (config ω).1 start ∈ finiteJumpEvent m ρ := by
    filter_upwards [hProcess.ae_infinite hd] with ω hi
    intro hf
    by_contra hj
    have hcap : ∀ i < m, dist (greedyPath (config ω).1 start i)
        (greedyPath (config ω).1 start (i + 1)) ≤ ρ :=
      fun i hi => (lt_of_not_ge (fun h => hj ⟨i, hi, h⟩)).le
    exact greedy_initial_volumes_of_step_cap hd (config ω).2 hi start m N hρ hcap hf
  have hmass : poissonGreedyLaw μ config start F ≤
      poissonGreedyLaw μ config start (finiteJumpEvent m ρ) := by
    change (μ.map (fun ω => greedyPath (config ω).1 start)) F ≤
      (μ.map (fun ω => greedyPath (config ω).1 start)) (finiteJumpEvent m ρ)
    rw [Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable start) hF,
      Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable start)
        (measurableSet_finiteJumpEvent m ρ)]
    exact measure_mono_ae hsub
  exact hmass.trans (hProcess.finite_jump_probability_le hd start m hρ)

theorem initialVolumeFailure_antitone {d : ℕ} (m N : ℕ) (ρ : ℝ)
    {v₁ v₂ V₁ V₂ : ℝ≥0∞} (hv : v₁ ≤ v₂) (hV : V₁ ≤ V₂) :
    initialVolumeFailure (d := d) m N ρ v₂ V₂ ⊆ initialVolumeFailure m N ρ v₁ V₁ := by
  rintro w ⟨n, hn, hbad⟩
  exact ⟨n, hn, fun h => hbad ⟨h.1.trans hv, h.2.trans hV⟩⟩

theorem initial_overlap_le_concentration_envelope {d m p : ℕ} (hd : 1 ≤ d)
    (hm : m ≤ d ^ p) {ρ : ℝ} (hv : volume (ball (0 : Space d) ρ) = d) :
    (m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)) ≤
      ENNReal.ofReal (concentrationErrorEnvelope p 0 d) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmR : (m : ℝ) ≤ (d : ℝ) ^ p := by exact_mod_cast hm
  have hreal : (m : ℝ) * ((Real.sqrt 3 / 2) ^ d * (d : ℝ)) ≤
      concentrationErrorEnvelope p 0 d := by
    calc
      _ ≤ (d : ℝ) ^ p * ((Real.sqrt 3 / 2) ^ d * (d : ℝ)) := by gcongr
      _ = (d : ℝ) ^ (p + 1) * (Real.sqrt 3 / 2) ^ d := by rw [pow_succ]; ring
      _ ≤ (d : ℝ) ^ (2 * p + 1) * (Real.sqrt 3 / 2) ^ d := by gcongr; omega
      _ ≤ _ := by
        unfold concentrationErrorEnvelope
        have h1 : 0 ≤ (d : ℝ) ^ (p + 1) * (1 / 2 : ℝ) ^ d := by positivity
        have h2 : 0 ≤ (d : ℝ) ^ (p + 0 + 1) * (Real.sqrt 15 / 4) ^ d := by positivity
        have h3 : 0 ≤ 3 * (d : ℝ) ^ p * Real.exp (-(d : ℝ)) := by positivity
        linarith
  rw [hv]
  simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow] using ENNReal.ofReal_le_ofReal hreal

/-- Uniformly through every polynomial initial horizon, the two local volume
conditions fail with probability smaller than any prescribed inverse power.
This does not include the thickened-growth part of the restart predicate. -/
theorem initial_volumes_eventually_good (p k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (config : Ω → Configuration d), UnitPoissonCountLaw μ config →
      ∀ (start : Space d) (m N : ℕ) (ρ : ℝ), m ≤ d ^ p → 0 < ρ →
      volume (ball (0 : Space d) ρ) = d →
      poissonGreedyLaw μ config start (initialVolumeFailure m N ρ
        (ENNReal.ofReal (ε / (d : ℝ) ^ k)) ((d : ℝ≥0∞) ^ (p + 1))) ≤
          ENNReal.ofReal (ε / (d : ℝ) ^ k) := by
  filter_upwards [concentrationErrorEnvelope_eventually_small p 0 k hε, eventually_ge_atTop 1]
    with d hd hd1 Ω _ μ config hProcess start m N ρ hm hρ hv
  have hfirst := (initial_overlap_le_concentration_envelope hd1 hm hv).trans
    (ENNReal.ofReal_le_ofReal hd)
  have hlarger : (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) ≤ (d : ℝ≥0∞) ^ (p + 1) := by
    rw [hv, pow_succ]
    exact mul_le_mul' (by exact_mod_cast hm) le_rfl
  apply (measure_mono (initialVolumeFailure_antitone m N ρ hfirst hlarger)).trans
  apply (hProcess.initial_volume_failure_le (by omega) start m N hρ).trans
  have he := concentration_error_le_envelope (V := 0) hv hm (by positivity : (0 : ℝ≥0∞) ≤ (d : ℝ≥0∞) ^ 0)
  exact (le_add_self.trans he).trans (ENNReal.ofReal_le_ofReal hd)

end Capacity
