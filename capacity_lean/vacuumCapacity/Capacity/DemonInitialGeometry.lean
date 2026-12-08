import Capacity.DemonThickenedHistoryVolume
import Capacity.DemonInitialVolumeControl

/-! All three geometric restart conditions hold simultaneously along an
initial polynomial cleaner trajectory, with one jump-cap error. The growth
condition retains the entire swept history. No H1 assumption is needed here.
The long-time density estimate remains separate. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

def initialGeometryFailure {d : ℕ} (m N : ℕ) (ρ M : ℝ) (v V : ℝ≥0∞) : Set (Path d) :=
  {w | ∃ n ≤ m, ¬ Demon.ConcentrationHistoryGeometry (w, w) n N ρ M v V}

theorem measurableSet_initialGeometryFailure {d : ℕ} (m N : ℕ) (ρ M : ℝ)
    (v V : ℝ≥0∞) : MeasurableSet (initialGeometryFailure (d := d) m N ρ M v V) := by
  have hg (n : ℕ) : MeasurableSet {w : Path d |
      Demon.ConcentrationHistoryGeometry (w, w) n N ρ M v V} :=
    (Demon.measurableSet_concentrationHistoryGeometry n N ρ M v V).preimage
      (measurable_id.prodMk measurable_id)
  unfold initialGeometryFailure
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : n ≤ m
  · simp only [hn, true_and]
    exact (hg n).compl
  · simp only [hn, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

theorem greedy_initial_geometry_of_step_cap {d p m : ℕ}
    (hd : 384 ≤ d) (hp : p + 1 ≤ d) (hm : m ≤ d ^ p)
    {S : Set (Space d)} (hl : LocallyFiniteConfiguration S) (hi : S.Infinite)
    (start : Space d) {ρ : ℝ} (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d)
    {v V : ℝ≥0∞}
    (hfirst : (m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d *
      volume (ball (0 : Space d) ρ)) ≤ v)
    (hlarger : (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) ≤ V)
    (hcap : ∀ i < m, dist (greedyPath S start i) (greedyPath S start (i + 1)) ≤ ρ) :
    greedyPath S start ∉ initialGeometryFailure m (d ^ 12) ρ 1 v V := by
  have hgood := greedy_initial_volumes_of_step_cap (by omega) hl hi start m (d ^ 12) hρ hcap
  rintro ⟨n, hn, hbad⟩
  have hvols : volume (ball (greedyPath S start n) ρ ∩
        closure (pathHistory (greedyPath S start) n)) ≤
        (m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)) ∧
      volume (ball (greedyPath S start n) (((d ^ 12 : ℕ) : ℝ) * ρ) ∩
        closure (pathHistory (greedyPath S start) n)) ≤
        (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) := by
    by_contra h
    exact hgood ⟨n, hn, h⟩
  apply hbad
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Demon.history_diagonal] using hvols.1.trans hfirst
  · simpa only [Demon.history_diagonal] using hvols.2.trans hlarger
  · intro s hs
    simpa only [one_mul] using Demon.polynomial_history_growth hd hp (hn.trans hm)
      (greedyPath S start, greedyPath S start) hρ hv
      (fun i hi => hcap i (lt_of_lt_of_le hi hn)) (greedyPath S start n) s hs

/-- Every saved time is covered by the same exceptional jump event. -/
theorem UnitPoissonCountLaw.initial_geometry_failure_le
    {d p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 384 ≤ d)
    (hp : p + 1 ≤ d) (hm : m ≤ d ^ p) (start : Space d)
    {ρ : ℝ} (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d)
    {v V : ℝ≥0∞}
    (hfirst : (m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d *
      volume (ball (0 : Space d) ρ)) ≤ v)
    (hlarger : (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) ≤ V) :
    poissonGreedyLaw μ config start (initialGeometryFailure m (d ^ 12) ρ 1 v V) ≤
      finiteComparisonError d m ρ := by
  let F := initialGeometryFailure (d := d) m (d ^ 12) ρ 1 v V
  have hF : MeasurableSet F := measurableSet_initialGeometryFailure m (d ^ 12) ρ 1 v V
  have hsub : ∀ᵐ ω ∂μ, greedyPath (config ω).1 start ∈ F →
      greedyPath (config ω).1 start ∈ finiteJumpEvent m ρ := by
    filter_upwards [hProcess.ae_infinite (by omega)] with ω hi
    intro hf
    by_contra hj
    have hcap : ∀ i < m, dist (greedyPath (config ω).1 start i)
        (greedyPath (config ω).1 start (i + 1)) ≤ ρ :=
      fun i hi => (lt_of_not_ge (fun h => hj ⟨i, hi, h⟩)).le
    exact greedy_initial_geometry_of_step_cap hd hp hm (config ω).2 hi start
      hρ hv hfirst hlarger hcap hf
  have hmass : poissonGreedyLaw μ config start F ≤
      poissonGreedyLaw μ config start (finiteJumpEvent m ρ) := by
    change (μ.map (fun ω => greedyPath (config ω).1 start)) F ≤
      (μ.map (fun ω => greedyPath (config ω).1 start)) (finiteJumpEvent m ρ)
    rw [Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable start) hF,
      Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable start)
        (measurableSet_finiteJumpEvent m ρ)]
    exact measure_mono_ae hsub
  exact hmass.trans (hProcess.finite_jump_probability_le (by omega) start m hρ)

/-- The full geometric predicate holds at every time in a polynomial initial
interval, with a super-polynomially small exceptional probability. -/
theorem initial_geometry_eventually_good (p k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (config : Ω → Configuration d), UnitPoissonCountLaw μ config →
      ∀ (start : Space d) (m : ℕ) (ρ : ℝ), m ≤ d ^ p → 0 < ρ →
      volume (ball (0 : Space d) ρ) = d →
      poissonGreedyLaw μ config start (initialGeometryFailure m (d ^ 12) ρ 1
        (ENNReal.ofReal (ε / (d : ℝ) ^ k)) ((d : ℝ≥0∞) ^ (p + 1))) ≤
          ENNReal.ofReal (ε / (d : ℝ) ^ k) := by
  filter_upwards [concentrationErrorEnvelope_eventually_small p 0 k hε,
    eventually_ge_atTop 384, eventually_ge_atTop (p + 1)]
    with d he hd hp Ω _ μ config hProcess start m ρ hm hρ hv
  have hfirst := (initial_overlap_le_concentration_envelope (by omega) hm hv).trans
    (ENNReal.ofReal_le_ofReal he)
  have hlarger : (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) ≤ (d : ℝ≥0∞) ^ (p + 1) := by
    rw [hv, pow_succ]
    exact mul_le_mul' (by exact_mod_cast hm) le_rfl
  apply (hProcess.initial_geometry_failure_le hd hp hm start hρ hv hfirst hlarger).trans
  have herr := concentration_error_le_envelope (V := 0) hv hm
    (by positivity : (0 : ℝ≥0∞) ≤ (d : ℝ≥0∞) ^ 0)
  exact (le_add_self.trans herr).trans (ENNReal.ofReal_le_ofReal he)

end Capacity
