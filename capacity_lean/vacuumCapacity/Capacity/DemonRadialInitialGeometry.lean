import Capacity.DemonRadialWindows
import Capacity.DemonInitialGeometry

/-! Actual initial radial geometry, simultaneously at all saved times.
The cutoff may be chosen independently of the polynomial saved horizon.
One jump-cap failure pays for the whole interval; H1 is not used here. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem polynomial_radial_scales {d : ℕ} (hd : 4 ≤ d) :
    4 * Real.sqrt d ≤ ((d ^ 32 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ∧
      Real.sqrt ((d ^ 12 : ℕ) : ℝ) ≤ ((d ^ 32 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / 2 := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hroot : ((d ^ 32 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (d : ℝ) ^ 8 := by
    push_cast
    rw [← Real.rpow_natCast (d : ℝ) 32, ← Real.rpow_mul (Nat.cast_nonneg d)]
    norm_num
  have hbase : Real.sqrt ((d ^ 12 : ℕ) : ℝ) = (d : ℝ) ^ 6 := by
    push_cast
    rw [show (d : ℝ) ^ 12 = ((d : ℝ) ^ 6) ^ 2 by ring,
      Real.sqrt_sq (by positivity : 0 ≤ (d : ℝ) ^ 6)]
  rw [hroot, hbase]
  constructor
  · have hs : Real.sqrt (d : ℝ) ≤ d := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
    have hpow := pow_le_pow_right₀ hd1 (by norm_num : (2 : ℕ) ≤ 8)
    nlinarith
  · have hs : (2 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hp : (d : ℝ) ^ 8 = (d : ℝ) ^ 6 * (d : ℝ) ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (d : ℝ) ^ 6)]

def initialRadialGeometryFailure {d : ℕ} (m N : ℕ) (ρ M : ℝ) (v V : ℝ≥0∞) : Set (Path d) :=
  {w | ∃ n ≤ m, ¬ Demon.RadialHistoryGeometry (w, w) n N ρ M v V}

theorem measurableSet_initialRadialGeometryFailure {d : ℕ} (m N : ℕ) (ρ M : ℝ)
    (v V : ℝ≥0∞) : MeasurableSet (initialRadialGeometryFailure (d := d) m N ρ M v V) := by
  have hg (n : ℕ) : MeasurableSet {w : Path d | Demon.RadialHistoryGeometry (w, w) n N ρ M v V} :=
    (Demon.measurableSet_radialHistoryGeometry n N ρ M v V).preimage
      (measurable_id.prodMk measurable_id)
  unfold initialRadialGeometryFailure
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : n ≤ m
  · simp only [hn, true_and]
    exact (hg n).compl
  · simp only [hn, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

theorem greedy_initial_radial_geometry_of_step_cap {d p m N : ℕ}
    (hd : 384 ≤ d) (hp : p + 1 ≤ d) (hm : m ≤ d ^ p)
    (hcut : Real.sqrt ((d ^ 12 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / 2)
    {S : Set (Space d)} (hl : LocallyFiniteConfiguration S) (hi : S.Infinite)
    (start : Space d) {ρ : ℝ} (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d)
    {v V : ℝ≥0∞}
    (hfirst : (m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d *
      volume (ball (0 : Space d) ρ)) ≤ v)
    (hlarger : (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) ≤ V)
    (hcap : ∀ i < m, dist (greedyPath S start i) (greedyPath S start (i + 1)) ≤ ρ) :
    greedyPath S start ∉ initialRadialGeometryFailure m N ρ 1 v V := by
  have hgood := greedy_initial_volumes_of_step_cap (by omega) hl hi start m N hρ hcap
  rintro ⟨n, hn, hbad⟩
  have hvols : volume (ball (greedyPath S start n) ρ ∩
        closure (pathHistory (greedyPath S start) n)) ≤
        (m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)) ∧
      volume (ball (greedyPath S start n) ((N : ℝ) * ρ) ∩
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
      (fun i hi => hcap i (lt_of_lt_of_le hi hn)) (greedyPath S start n) s (hcut.trans hs)

theorem UnitPoissonCountLaw.initial_radial_geometry_failure_le
    {d p m N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 384 ≤ d)
    (hp : p + 1 ≤ d) (hm : m ≤ d ^ p)
    (hcut : Real.sqrt ((d ^ 12 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / 2)
    (start : Space d) {ρ : ℝ} (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d)
    {v V : ℝ≥0∞}
    (hfirst : (m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d *
      volume (ball (0 : Space d) ρ)) ≤ v)
    (hlarger : (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) ≤ V) :
    poissonGreedyLaw μ config start (initialRadialGeometryFailure m N ρ 1 v V) ≤
      finiteComparisonError d m ρ := by
  let F := initialRadialGeometryFailure (d := d) m N ρ 1 v V
  have hF : MeasurableSet F := measurableSet_initialRadialGeometryFailure m N ρ 1 v V
  have hsub : ∀ᵐ ω ∂μ, greedyPath (config ω).1 start ∈ F →
      greedyPath (config ω).1 start ∈ finiteJumpEvent m ρ := by
    filter_upwards [hProcess.ae_infinite (by omega)] with ω hi
    intro hf
    by_contra hj
    have hcap : ∀ i < m, dist (greedyPath (config ω).1 start i)
        (greedyPath (config ω).1 start (i + 1)) ≤ ρ :=
      fun i hi => (lt_of_not_ge (fun h => hj ⟨i, hi, h⟩)).le
    exact greedy_initial_radial_geometry_of_step_cap hd hp hm hcut (config ω).2 hi start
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

theorem initial_radial_geometry_eventually_good (p k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (config : Ω → Configuration d), UnitPoissonCountLaw μ config →
      ∀ (start : Space d) (m N : ℕ) (ρ : ℝ), m ≤ d ^ p → 0 < ρ →
      volume (ball (0 : Space d) ρ) = d →
      Real.sqrt ((d ^ 12 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / 2 →
      poissonGreedyLaw μ config start (initialRadialGeometryFailure m N ρ 1
        (ENNReal.ofReal (ε / (d : ℝ) ^ k)) ((d : ℝ≥0∞) ^ (p + 1))) ≤
          ENNReal.ofReal (ε / (d : ℝ) ^ k) := by
  filter_upwards [concentrationErrorEnvelope_eventually_small p 0 k hε,
    eventually_ge_atTop 384, eventually_ge_atTop (p + 1)]
    with d he hd hp Ω _ μ config hProcess start m N ρ hm hρ hv hcut
  have hfirst := (initial_overlap_le_concentration_envelope (by omega) hm hv).trans
    (ENNReal.ofReal_le_ofReal he)
  have hlarger : (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) ≤ (d : ℝ≥0∞) ^ (p + 1) := by
    rw [hv, pow_succ]
    exact mul_le_mul' (by exact_mod_cast hm) le_rfl
  apply (hProcess.initial_radial_geometry_failure_le hd hp hm hcut start hρ hv hfirst hlarger).trans
  have herr := concentration_error_le_envelope (V := 0) hv hm
    (by positivity : (0 : ℝ≥0∞) ≤ (d : ℝ≥0∞) ^ 0)
  exact (le_add_self.trans herr).trans (ENNReal.ofReal_le_ofReal he)

end Capacity
