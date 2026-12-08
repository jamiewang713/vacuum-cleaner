import Capacity.DemonHistoryAvoidance

/-! Coupling-error estimates at times selected from the observed demon history.
The value infinity contributes no mass. No finite deterministic upper bound
on the selected time is required. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem UnitPoissonCountLaw.demon_selected_disagreement_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (τ : E × Ω → ℕ∞) (H : ℕ) (B : Set (E × Ω))
    (hB : ∀ n : ℕ, MeasurableSet[Demon.processInformation config π start n]
      (B ∩ {p | τ p = (n : ℕ∞)}))
    {ε : ℝ≥0∞}
    (hε : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      poissonGreedyLaw μ config 0
        {w | ((Demon.observation config π start n p).2, w) ∈
          Demon.couplingFailureTest D n H} ≤ ε) :
    ((ν.prod μ).prod μ) {p | p.1 ∈ B ∧ ∃ n : ℕ,
      τ p.1 = (n : ℕ∞) ∧ ∃ k ≤ H,
        Demon.path (config p.1.2).1 π p.1.1 start (n + k) ≠
          Demon.freshSample config π start n p k} ≤
      (ν.prod μ) (B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)}) * ε := by
  let Q : ℕ → Set (E × Ω) := fun n => B ∩ {p | τ p = (n : ℕ∞)}
  let A : ℕ → Set ((E × Ω) × Ω) := fun n => {p | p.1 ∈ Q n ∧ ∃ k ≤ H,
    Demon.path (config p.1.2).1 π p.1.1 start (n + k) ≠
      Demon.freshSample config π start n p k}
  have hQ (n : ℕ) : MeasurableSet (Q n) :=
    (Demon.measurable_observation hc π hD start n).comap_le _ (hB n)
  have hQdj : Pairwise (fun n m : ℕ => Disjoint (Q n) (Q m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro p hn hm
    apply hnm
    exact_mod_cast hn.2.symm.trans hm.2
  have hA (n : ℕ) : ((ν.prod μ).prod μ) (A n) ≤ (ν.prod μ) (Q n) * ε :=
    hProcess.demon_restart_disagreement_past_le hc hd ν π hD start n H (hB n)
      (fun p hp => hε n p hp.1 hp.2)
  have hl : {p : (E × Ω) × Ω | p.1 ∈ B ∧ ∃ n : ℕ,
      τ p.1 = (n : ℕ∞) ∧ ∃ k ≤ H,
        Demon.path (config p.1.2).1 π p.1.1 start (n + k) ≠
          Demon.freshSample config π start n p k} = ⋃ n, A n := by
    ext p
    simp only [A, Q, mem_iUnion, mem_ofPred_eq, mem_inter_iff]
    tauto
  have hr : B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)} = ⋃ n, Q n := by
    ext p
    simp only [Q, mem_iUnion, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [hl, hr, measure_iUnion hQdj hQ]
  calc
    _ ≤ ∑' n, ((ν.prod μ).prod μ) (A n) := measure_iUnion_le _
    _ ≤ ∑' n, (ν.prod μ) (Q n) * ε := ENNReal.tsum_le_tsum hA
    _ = _ := ENNReal.tsum_mul_right

/-- A usable quantitative selected-time estimate: H1 supplies the late term;
short-time history returns and exit are explicit local hypotheses. -/
theorem UnitPoissonCountLaw.demon_selected_disagreement_le_of_growth
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (τ : E × Ω → ℕ∞) (B : Set (E × Ω))
    (hB : ∀ n : ℕ, MeasurableSet[Demon.processInformation config π start n]
      (B ∩ {p | τ p = (n : ℕ∞)}))
    {N H : ℕ} {M : ℝ} {ε₀ εD : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hmass : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      ∀ ρ : ℝ, Real.sqrt (N : ℝ) ≤ ρ →
        volume (cthickening (Real.sqrt d)
          (Demon.history (Demon.observation config π start n p).2 n) ∩
            ball ((Demon.observation config π start n p).2.2 n) ρ) ≤
              ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2)))
    (hearly : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      poissonGreedyLaw μ config 0 {w | ((Demon.observation config π start n p).2, w) ∈
        Demon.historyHitTest n N} ≤ ε₀)
    (hexit : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      poissonGreedyLaw μ config 0 {w | ((Demon.observation config π start n p).2, w) ∈
        Demon.domainExitTest D n (N + H)} ≤ εD) :
    ((ν.prod μ).prod μ) {p | p.1 ∈ B ∧ ∃ n : ℕ,
      τ p.1 = (n : ℕ∞) ∧ ∃ k ≤ N + H,
        Demon.path (config p.1.2).1 π p.1.1 start (n + k) ≠
          Demon.freshSample config π start n p k} ≤
      (ν.prod μ) (B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)}) *
        (ε₀ +
          (ENNReal.ofReal C * ENNReal.ofReal M *
            ENNReal.ofReal (growthClearanceCoefficient d 0)) *
            ENNReal.ofReal ((N : ℝ) ^ (1 - growthClearanceExponent d) /
              (growthClearanceExponent d - 1)) + εD) := by
  apply hProcess.demon_selected_disagreement_le hc (by omega) ν π hD start τ (N + H) B hB
  intro n p hp ht
  exact (hProcess.demon_failure_probability_le_of_growth hd hH1 D
    (Demon.observation config π start n p).2 n hN hT hM hscale
    (hmass n p hp ht)).trans
      (add_le_add (add_le_add (hearly n p hp ht) le_rfl) (hexit n p hp ht))

end Capacity
