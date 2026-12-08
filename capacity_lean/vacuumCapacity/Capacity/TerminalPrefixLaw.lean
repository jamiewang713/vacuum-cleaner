import Capacity.TerminalClearance
import Capacity.PrefixConcatenation
import Capacity.PoissonTranslation

/-! The terminal H1 error remains uniform after the fresh starting point is
selected by an independent prefix. The section bounds below are derived
from H1 and the original Poisson translation law, not new model premises. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

theorem PrefixConcatenationLaw.fresh_step_upper {d : ℕ}
    {law : Parameters.FreshLaw d} {start : Space d} {n : ℕ}
    {γ : Measure (Path d × Path d)} (hγ : PrefixConcatenationLaw law start n γ)
    [IsProbabilityMeasure (law start)] [IsProbabilityMeasure (law 0)]
    {S : Set (Path d)} {E : Set (Path d × Path d)} (hS : MeasurableSet S)
    (hE : MeasurableSet E) (hfreezeS : ∀ v, freezePath n v ∈ S ↔ v ∈ S)
    (hfreezeE : ∀ u v, (freezePath n u, v) ∈ E ↔ (u, v) ∈ E)
    (q : ℝ≥0∞) (hfresh : ∀ u ∈ S, law 0 {v | (u, v) ∈ E} ≤ q) :
    γ {p | p.1 ∈ S ∧ p ∈ E} ≤ q * law start S := by
  let ν := (law start).map (freezePath n)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_freezePath n).aemeasurable
  let A : Set (Path d × Path d) := {p | p.1 ∈ S ∧ p ∈ E}
  have hA : MeasurableSet A := (hS.preimage measurable_fst).inter hE
  have hνS : ν S = law start S := by
    rw [Measure.map_apply (measurable_freezePath n) hS]
    congr 1
    ext u
    exact hfreezeS u
  have hmass : γ A = (ν.prod (law 0)) A := by
    have hm : Measurable (fun p : Path d × Path d => (freezePath n p.1, p.2)) :=
      ((measurable_freezePath n).comp measurable_fst).prodMk measurable_snd
    rw [← hγ.prefix_suffix_law, Measure.map_apply hm hA]
    congr 1
    ext p
    simp only [mem_preimage, A, mem_ofPred_eq]
    exact ((hfreezeS p.1).and (hfreezeE p.1 p.2)).symm
  change γ A ≤ q * law start S
  rw [hmass, Measure.prod_apply hA, ← hνS]
  calc
    _ ≤ ∫⁻ u, S.indicator (fun _ => q) u ∂ν := by
      apply lintegral_mono
      intro u
      by_cases hu : u ∈ S
      · simpa only [A, preimage_ofPred_eq, mem_ofPred_eq, hu, true_and,
          indicator_of_mem hu] using hfresh u hu
      · simp [A, hu]
    _ = _ := lintegral_indicator_const hS q

theorem PrefixConcatenationLaw.poisson_terminal_suffix_prefix_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : 0 ≤ p.a) (haL : p.a ≤ p.L) {C : ℝ} (hC : 0 ≤ C)
    (hH1 : H1 (poissonGreedyLaw μ config) p.T C)
    {start : Space d} {t : ℕ} {γ : Measure (Path d × Path d)}
    (hγ : PrefixConcatenationLaw (poissonGreedyLaw μ config) start t γ)
    {A : Set (Space d)} (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {S : Set (Path d)} (hS : MeasurableSet S)
    (hfreeze : ∀ v, freezePath t v ∈ S ↔ v ∈ S) :
    γ {uv | uv.1 ∈ S ∧ (fun n => uv.1 t + uv.2 n) ∈
      p.terminalClearanceFailure (p.obstacle A) t} ≤
        ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 8)) * poissonGreedyLaw μ config start S := by
  let law := poissonGreedyLaw μ config
  let := hProcess.greedyLaw_isProbabilityMeasure start
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  let E : Set (Path d × Path d) := {uv | (fun n => uv.1 t + uv.2 n) ∈
    p.terminalClearanceFailure (p.obstacle A) t}
  have hEvent := p.terminalClearanceFailure_measurable (p.obstacle A) t
  have hE : MeasurableSet E := hEvent.preimage (by fun_prop)
  apply hγ.fresh_step_upper hS hE hfreeze
    (fun u v => by simp only [E, mem_ofPred_eq, freezePath, min_self])
  intro u _
  let := hProcess.greedyLaw_isProbabilityMeasure (u t)
  have hb := p.terminal_clearance_failure_bound hp hd ha haL hC hH1 (u t) hA hn t
  have hlaw : law (u t) = (law 0).map (fun v : Path d => fun n => u t + v n) :=
    congrFun hProcess.poissonGreedyLaw_eq_translatedFreshLaw (u t)
  change law (u t) (p.terminalClearanceFailure (p.obstacle A) t) ≤ _ at hb
  rw [hlaw, Measure.map_apply (by fun_prop) hEvent] at hb
  exact hb

theorem PrefixConcatenationLaw.poisson_truncated_escape_cell_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : 0 ≤ p.a) (haL : p.a ≤ p.L) {C : ℝ} (hC : 0 ≤ C)
    (hH1 : H1 (poissonGreedyLaw μ config) p.T C)
    {start : Space d} {t : ℕ} {γ : Measure (Path d × Path d)}
    (hγ : PrefixConcatenationLaw (poissonGreedyLaw μ config) start t γ)
    {A : Set (Space d)} (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) (k : GridIndex d) :
    γ {uv | uv.1 t ∈ p.cell k ∧ (fun n => uv.1 t + uv.2 n) ∈
      p.truncatedEscapeEvent (p.obstacle A) t} ≤
        (p.escapeWeight (poissonGreedyLaw μ config) A k +
          ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 8))) *
            poissonGreedyLaw μ config start {v | v t ∈ p.cell k} := by
  let law := poissonGreedyLaw μ config
  let := hProcess.greedyLaw_isProbabilityMeasure start
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  let S : Set (Path d) := {v | v t ∈ p.cell k}
  let E : Set (Path d × Path d) := {uv | (fun n => uv.1 t + uv.2 n) ∈
    p.truncatedEscapeEvent (p.obstacle A) t}
  have hS : MeasurableSet S := (p.cell_measurable k).preimage (measurable_pi_apply t)
  have hEvent := p.truncatedEscapeEvent_measurable (E := p.obstacle A) isClosed_cthickening.measurableSet t
  have hE : MeasurableSet E := hEvent.preimage (by fun_prop)
  apply hγ.fresh_step_upper hS hE
    (fun v => by simp only [S, mem_ofPred_eq, freezePath, min_self])
    (fun u v => by simp only [E, mem_ofPred_eq, freezePath, min_self])
  intro u hu
  let := hProcess.greedyLaw_isProbabilityMeasure (u t)
  have hb := p.truncated_escape_le_full_add_terminal_error hp hd ha haL hC hH1 (u t) hA hn t
  have hweight : law (u t) (p.escapeEvent (p.obstacle A)) ≤ p.escapeWeight law A k :=
    le_iSup_of_le (u t) (le_iSup_of_le hu le_rfl)
  have hlaw : law (u t) = (law 0).map (fun v : Path d => fun n => u t + v n) :=
    congrFun hProcess.poissonGreedyLaw_eq_translatedFreshLaw (u t)
  have hbound := hb.trans (add_le_add hweight le_rfl)
  change law (u t) (p.truncatedEscapeEvent (p.obstacle A) t) ≤ _ at hbound
  rw [hlaw, Measure.map_apply (by fun_prop) hEvent] at hbound
  exact hbound

theorem sum_poisson_terminal_prefix_errors_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : 0 ≤ p.a) (haL : p.a ≤ p.L) {C : ℝ} (hC : 0 ≤ C)
    (hH1 : H1 (poissonGreedyLaw μ config) p.T C) (start : Space d)
    (γ : ℕ → Measure (Path d × Path d))
    (hγ : ∀ j < p.localExitTime, PrefixConcatenationLaw (poissonGreedyLaw μ config) start (j + 1) (γ j))
    {A : Set (Space d)} (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) :
    (∑ j ∈ Finset.range p.localExitTime,
      γ j {uv | (fun n => uv.1 (j + 1) + uv.2 n) ∈
        p.terminalClearanceFailure (p.obstacle A) (j + 1)}) ≤
          ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 16)) := by
  let := hProcess.greedyLaw_isProbabilityMeasure start
  calc
    _ ≤ ∑ _j ∈ Finset.range p.localExitTime, ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 8)) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := (hγ j (Finset.mem_range.mp hj)).poisson_terminal_suffix_prefix_bound
        hProcess p hp hd ha haL hC hH1 hA hn (S := Set.univ) MeasurableSet.univ (fun _ => Iff.rfl)
      simpa only [Set.mem_univ, true_and, measure_univ, mul_one] using h
    _ = ENNReal.ofReal ((p.localExitTime : ℝ) * (C * p.r ^ (-(d : ℝ) / 8))) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (p.localExitTime : ℝ)), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (p.local_exit_time_terminal_error_bound hp hd hC)

end Capacity
