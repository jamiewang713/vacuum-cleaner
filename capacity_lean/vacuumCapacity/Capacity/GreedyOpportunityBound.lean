import Capacity.SelectedTrialBound
import Capacity.OpportunityConcentration

/-! The opportunity-count bound for the forward greedy rule. The trial filtration,
stopping times, terminal case, and stopping-time transfer of access are derived.
CellDiscoveryInformation supplies adaptedness and locality for the active-cell catalogue;
its conditional access remains to be proved. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity.Parameters

theorem selected_trialSuccessCount_log_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {Ω : Type*} (W : Ω → Path d) (active : Ω → ℕ → Prop)
    (hlocal : ∀ ω n, active ω n → W ω n ∈ p.enlargedBall)
    (ω : Ω) (N : ℕ) {τ : ℕ} (hτ : 0 < τ)
    (hstop : (τ : ℕ∞) ≤ shallowSpendingTime p.R (W ω))
    (hN : N ≤ (keptOpportunities (active ω) ⌈40 * p.r ^ 2⌉₊ τ).card) :
    (trialSuccessCount (selectedTrialFailure W active p.enlargedBall
      (Metric.ball 0 ((1 - 3 / (d : ℝ)) * p.R))
      ⌈40 * p.r ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊) N ω : ℝ) <
      2 * Real.log p.R ^ 3 + 1 := by
  let origin := fun i => WithTop.untopD 0 (selectedOpportunityTime (active ω) ⌈40 * p.r ^ 2⌉₊ i)
  have hr : 0 < p.r := (Real.exp_pos _).trans_le hp.2.2.1
  have hgap : 0 < ⌈40 * p.r ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have htime (i : ℕ) (hi : i < N) :
      selectedOpportunityTime (active ω) ⌈40 * p.r ^ 2⌉₊ i < τ :=
    (selectedOpportunityTime_lt_iff _ _ _ _).mpr (hi.trans_le hN)
  have horigin (i : ℕ) (hi : i < N) :
      selectedOpportunityTime (active ω) ⌈40 * p.r ^ 2⌉₊ i = origin i := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (htime i hi))
    simp only [origin, ← hs, WithTop.untopD_coe]
    rfl
  have hstart (i : ℕ) (hi : i < N) : origin i < τ ∧ W ω (origin i) ∈ p.enlargedBall := by
    have ht := htime i hi
    rw [horigin i hi] at ht
    exact ⟨by exact_mod_cast ht,
      hlocal ω (origin i) (selectedOpportunityTime_active (active ω) hgap (horigin i hi))⟩
  have hsep (i j : ℕ) (hij : i < j) (hj : j < N) :
      origin i + ⌈40 * p.r ^ 2⌉₊ ≤ origin j :=
    selectedOpportunityTime_separated (active ω) hgap hij (horigin i (hij.trans hj)) (horigin j hj)
  rw [selected_trialSuccessCount_eq_of_finite W active p.enlargedBall
    (Metric.ball 0 ((1 - 3 / (d : ℝ)) * p.R))
    ⌈40 * p.r ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊ N ω origin horigin]
  exact p.indexed_countingSuccesses_log_bound hp (W ω) origin N hτ hstop hstart hsep

/-- Only adapted local activity and deterministic-time conditional access remain as
application premises. The selected-trial information and terminal case are proved. -/
theorem greedy_opportunity_count_log_tail {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀) (W : Ω → Path d)
    (hW : ∀ n, Measurable[f n] (fun ω => W ω n))
    (active : Ω → ℕ → Prop) (hactive : ∀ n, MeasurableSet[f n] {ω | active ω n})
    (hlocal : ∀ ω n, active ω n → W ω n ∈ p.enlargedBall)
    (τ : Ω → ℕ) (hτ : ∀ ω, 0 < τ ω)
    (hstop : ∀ ω, (τ ω : ℕ∞) ≤ shallowSpendingTime p.R (W ω))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (haccess : ∀ s (B : Set Ω), MeasurableSet[f s] B →
      ENNReal.ofReal α * μ (B ∩ {ω | active ω s}) ≤
        μ (B ∩ {ω | active ω s} ∩
          {ω | countingSuccess (W ω) p.enlargedBall (Metric.ball 0 ((1 - 3 / (d : ℝ)) * p.R))
            ⌈40 * p.r ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊ s})) :
    μ {ω | ⌈8 * Real.log p.T ^ 3 / α⌉₊ ≤
      (keptOpportunities (active ω) ⌈40 * p.r ^ 2⌉₊ (τ ω)).card} ≤
      ENNReal.ofReal (Real.exp (-(Real.log p.T ^ 3))) := by
  let N := ⌈8 * Real.log p.T ^ 3 / α⌉₊
  let k := ⌊2 * Real.log p.R ^ 3 + 1⌋₊
  have hr : 0 < p.r := (Real.exp_pos _).trans_le hp.2.2.1
  have hgap : 0 < ⌈40 * p.r ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have htail := selected_trialSuccessCount_exp_tail μ f W hW active hactive
    (show MeasurableSet p.enlargedBall from measurableSet_ball)
    (show MeasurableSet (Metric.ball (0 : Space d) ((1 - 3 / (d : ℝ)) * p.R)) from measurableSet_ball)
    hlocal hgap ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊ hα0.le hα1 haccess N k
  apply (measure_mono ?_).trans (htail.trans ?_)
  · intro ω hω
    exact Nat.le_floor (p.selected_trialSuccessCount_log_bound hp W active hlocal ω N
      (hτ ω) (hstop ω) hω).le
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hbudget := p.opportunity_budget_log_cube hp
    have hceil : 8 * Real.log p.T ^ 3 ≤ α * N := by
      have h := (div_le_iff₀ hα0).mp (Nat.le_ceil (8 * Real.log p.T ^ 3 / α))
      simpa only [mul_comm] using h
    dsimp [k]
    linarith

end Capacity.Parameters
