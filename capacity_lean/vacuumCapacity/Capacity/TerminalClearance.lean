import Capacity.BufferedAvoidanceUniform
import Capacity.LocalExitScales
import Capacity.EscapeHistoryMeasurability

/-! Restore the terminal clearance interval omitted by a positive split.
H1 supplies its probability bound directly for every fresh starting point.
The additional error is explicit and is not represented as a coupling tail. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Parameters

def terminalClearanceFailure {d : ℕ} (p : Parameters d) (E : Set (Space d))
    (t : ℕ) : Set (Path d) :=
  {v | ∃ n : ℕ, p.r ^ 2 / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * p.R ^ 2 ∧
    ⌊3 * p.R ^ 2⌋₊ < t + n ∧
    infEDist (v n) E ≤ ENNReal.ofReal ((n : ℝ) ^ (4 * p.xi))}

def truncatedEscapeEvent {d : ℕ} (p : Parameters d) (E : Set (Space d))
    (t : ℕ) : Set (Path d) :=
  {v |
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * p.R ^ 2 → v n ∉ E) ∧
    (∀ n : ℕ, p.r ^ 2 / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * p.R ^ 2 →
      t + n ≤ ⌊3 * p.R ^ 2⌋₊ →
      ENNReal.ofReal ((n : ℝ) ^ (4 * p.xi)) < infEDist (v n) E) ∧
    (∀ n : ℕ, 40 * p.r ^ 2 ≤ (n : ℝ) → (n : ℝ) ≤ 2 * p.R ^ 2 →
      v n ∉ p.enlargedBall) ∧
    (∀ n : ℕ, p.R ^ 2 ≤ (n : ℝ) → (n : ℝ) ≤ 2 * p.R ^ 2 →
      v n ∈ p.innerBall)}

theorem terminalClearanceFailure_measurable {d : ℕ} (p : Parameters d)
    (E : Set (Space d)) (t : ℕ) : MeasurableSet (p.terminalClearanceFailure E t) := by
  simp only [terminalClearanceFailure, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_le (continuous_infEDist.measurable.comp (measurable_pi_apply n)) measurable_const)))

theorem truncatedEscapeEvent_measurable {d : ℕ} (p : Parameters d)
    {E : Set (Space d)} (hE : MeasurableSet E) (t : ℕ) :
    MeasurableSet (p.truncatedEscapeEvent E t) := by
  simp only [truncatedEscapeEvent, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter (fun _ : 1 ≤ n =>
    MeasurableSet.iInter (fun _ : (n : ℝ) ≤ 2 * p.R ^ 2 =>
      (hE.preimage (measurable_pi_apply n)).compl)))).inter ?_
  refine (MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter
    (fun _ : p.r ^ 2 / 2 ≤ (n : ℝ) => MeasurableSet.iInter
      (fun _ : (n : ℝ) ≤ 3 * p.R ^ 2 => MeasurableSet.iInter
        (fun _ : t + n ≤ ⌊3 * p.R ^ 2⌋₊ =>
          measurableSet_lt measurable_const (continuous_infEDist.measurable.comp
            (measurable_pi_apply n))))))).inter ?_
  exact (MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter
    (fun _ : 40 * p.r ^ 2 ≤ (n : ℝ) => MeasurableSet.iInter
      (fun _ : (n : ℝ) ≤ 2 * p.R ^ 2 =>
        (measurableSet_ball.preimage (measurable_pi_apply n)).compl)))).inter
    (MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter
      (fun _ : p.R ^ 2 ≤ (n : ℝ) => MeasurableSet.iInter
        (fun _ : (n : ℝ) ≤ 2 * p.R ^ 2 =>
          measurableSet_ball.preimage (measurable_pi_apply n)))))

theorem escapeEvent_eq_truncated_diff_terminal {d : ℕ} (p : Parameters d)
    (E : Set (Space d)) (t : ℕ) :
    p.escapeEvent E = p.truncatedEscapeEvent E t \ p.terminalClearanceFailure E t := by
  ext v
  constructor
  · intro hv
    refine ⟨⟨hv.1, fun n hn hN _ => hv.2.1 n hn hN, hv.2.2⟩, ?_⟩
    rintro ⟨n, hn, hN, _, hbad⟩
    exact (not_le_of_gt (hv.2.1 n hn hN)) hbad
  · rintro ⟨hv, hterminal⟩
    refine ⟨hv.1, ?_, hv.2.2⟩
    intro n hn hN
    by_cases hclock : t + n ≤ ⌊3 * p.R ^ 2⌋₊
    · exact hv.2.1 n hn hN hclock
    · by_contra hbad
      exact hterminal ⟨n, hn, hN, lt_of_not_ge hclock, le_of_not_gt hbad⟩

theorem three_R_sq_lt_T {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    3 * p.R ^ 2 < p.T := by
  have hT : 0 < p.T := (Real.exp_pos _).trans hp.2.1
  have hR : p.R ^ 2 = p.T / 4 := by
    unfold R
    rw [div_pow, Real.sq_sqrt hT.le]
    norm_num
  rw [hR]
  linarith

theorem terminalClearanceFailure_subset_buffered {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (ha : 0 ≤ p.a) (haL : p.a ≤ p.L)
    (A : Set (Space d)) (t : ℕ) :
    p.terminalClearanceFailure (p.obstacle A) t ⊆ p.bufferedClearanceFailure A := by
  rintro v ⟨n, hn, hN, _, hnear⟩
  have hnlate : ⌊p.r ^ 2 / 2⌋₊ ≤ n :=
    by exact_mod_cast (Nat.floor_le (show 0 ≤ p.r ^ 2 / 2 by positivity)).trans hn
  refine ⟨n, hnlate, hN.trans_lt (p.three_R_sq_lt_T hp), ?_⟩
  have hmem : v n ∈ cthickening ((n : ℝ) ^ (4 * p.xi)) (p.obstacle A) := hnear
  have hsum := cthickening_cthickening_subset
    (show 0 ≤ (n : ℝ) ^ (4 * p.xi) by positivity) (sub_nonneg.mpr haL) A hmem
  exact cthickening_mono (by linarith [show 0 ≤ (n : ℝ) ^ (4 * p.xi) by positivity] :
    (n : ℝ) ^ (4 * p.xi) + (p.L - p.a) ≤ p.L + 2 * (n : ℝ) ^ (4 * p.xi)) A hsum

theorem buffered_nonheavy_avoidance_uniform {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) {law : FreshLaw d} {C : ℝ}
    (hC : 0 ≤ C) (hH1 : H1 law p.T C) (start : Space d) [IsProbabilityMeasure (law start)]
    {A : Set (Space d)} (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) :
    law start (p.bufferedClearanceFailure A) ≤ ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 8)) := by
  apply (p.buffered_nonheavy_avoidance_bound hp hH1 start hA hn).trans
  rw [ENNReal.ofReal_mul hC]
  gcongr
  exact p.buffered_avoidance_uniform_bound hp hd

theorem terminal_clearance_failure_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : 0 ≤ p.a) (haL : p.a ≤ p.L)
    {law : FreshLaw d} {C : ℝ} (hC : 0 ≤ C) (hH1 : H1 law p.T C)
    (start : Space d) [IsProbabilityMeasure (law start)]
    {A : Set (Space d)} (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) (t : ℕ) :
    law start (p.terminalClearanceFailure (p.obstacle A) t) ≤
      ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 8)) :=
  (measure_mono (p.terminalClearanceFailure_subset_buffered hp ha haL A t)).trans
    (p.buffered_nonheavy_avoidance_uniform hp hd hC hH1 start hA hn)

theorem truncated_escape_le_full_add_terminal_error {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : 0 ≤ p.a) (haL : p.a ≤ p.L)
    {law : FreshLaw d} {C : ℝ} (hC : 0 ≤ C) (hH1 : H1 law p.T C)
    (start : Space d) [IsProbabilityMeasure (law start)]
    {A : Set (Space d)} (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) (t : ℕ) :
    law start (p.truncatedEscapeEvent (p.obstacle A) t) ≤
      law start (p.escapeEvent (p.obstacle A)) + ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 8)) := by
  have hsub : p.truncatedEscapeEvent (p.obstacle A) t ⊆
      p.escapeEvent (p.obstacle A) ∪ p.terminalClearanceFailure (p.obstacle A) t := by
    rw [p.escapeEvent_eq_truncated_diff_terminal]
    exact subset_sdiff_union _ _
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (p.terminal_clearance_failure_bound hp hd ha haL hC hH1 start hA hn t)))

theorem local_exit_time_terminal_error_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    (p.localExitTime : ℝ) * (C * p.r ^ (-(d : ℝ) / 8)) ≤ C * p.r ^ (-(d : ℝ) / 16) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr : 0 < p.r := zero_lt_one.trans_le hr1
  calc
    _ ≤ p.r ^ (3 / 2 : ℝ) * (C * p.r ^ (-(d : ℝ) / 8)) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ = C * p.r ^ ((3 / 2 : ℝ) - (d : ℝ) / 8) := by
      rw [show (3 / 2 : ℝ) - (d : ℝ) / 8 = 3 / 2 + (-(d : ℝ) / 8) by ring, Real.rpow_add hr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hC

theorem sum_terminal_clearance_errors_le {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : 0 ≤ p.a) (haL : p.a ≤ p.L)
    {law : FreshLaw d} {C : ℝ} (hC : 0 ≤ C) (hH1 : H1 law p.T C)
    (starts : ℕ → Space d) (hprob : ∀ j, IsProbabilityMeasure (law (starts j)))
    {A : Set (Space d)} (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) :
    (∑ j ∈ Finset.range p.localExitTime,
      law (starts j) (p.terminalClearanceFailure (p.obstacle A) (j + 1))) ≤
        ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 16)) := by
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  calc
    _ ≤ ∑ _j ∈ Finset.range p.localExitTime, ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 8)) := by
      apply Finset.sum_le_sum
      intro j _
      let := hprob j
      exact p.terminal_clearance_failure_bound hp hd ha haL hC hH1 (starts j) hA hn (j + 1)
    _ = ENNReal.ofReal ((p.localExitTime : ℝ) * (C * p.r ^ (-(d : ℝ) / 8))) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ (p.localExitTime : ℝ)),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (p.local_exit_time_terminal_error_bound hp hd hC)

end Capacity.Parameters
