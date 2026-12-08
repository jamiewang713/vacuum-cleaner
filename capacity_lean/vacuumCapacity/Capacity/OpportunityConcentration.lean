import Capacity.StoppedTrialBound

/-! Combining the proved spending budget with adapted trial concentration. The
conditional access and information conditions are explicit application obligations,
not additional assumptions of the main theorem. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity.Parameters

def opportunitySuccess {d : ℕ} (p : Parameters d) {Ω : Type*}
    (W : Ω → Path d) (origin : Ω → ℕ → ℕ) (i : ℕ) : Set Ω :=
  {ω | countingSuccess (W ω) p.enlargedBall (Metric.ball 0 ((1 - 3 / (d : ℝ)) * p.R))
    ⌈40 * p.r ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊ (origin ω i)}

theorem indexed_countingSuccesses_log_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (W : Path d) (origin : ℕ → ℕ) (N : ℕ) {τ : ℕ}
    (hτ : 0 < τ) (hstop : (τ : ℕ∞) ≤ shallowSpendingTime p.R W)
    (hstart : ∀ i < N, origin i < τ ∧ W (origin i) ∈ p.enlargedBall)
    (hsep : ∀ i j, i < j → j < N → origin i + ⌈40 * p.r ^ 2⌉₊ ≤ origin j) :
    ((((Finset.range N).filter (fun i =>
      countingSuccess W p.enlargedBall (Metric.ball 0 ((1 - 3 / (d : ℝ)) * p.R))
        ⌈40 * p.r ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊ (origin i))).card) : ℝ) <
      2 * Real.log p.R ^ 3 + 1 := by
  classical
  let I := (Finset.range N).filter (fun i =>
    countingSuccess W p.enlargedBall (Metric.ball 0 ((1 - 3 / (d : ℝ)) * p.R))
      ⌈40 * p.r ^ 2⌉₊ ⌊2 * p.R ^ 2⌋₊ ⌈p.R ^ 2 / 2⌉₊ (origin i))
  have hr : 0 < p.r := (Real.exp_pos _).trans_le hp.2.2.1
  have hgap : 0 < ⌈40 * p.r ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hlt (i j : ℕ) (hij : i < j) (hj : j < N) : origin i < origin j := by
    have := hsep i j hij hj
    omega
  have hiN (i : ℕ) (hi : i ∈ I) : i < N :=
    Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hinj : Set.InjOn origin (I : Set ℕ) := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with hij | hij | hji
    · have := hlt i j hij (hiN j hj); omega
    · exact hij
    · have := hlt j i hji (hiN i hi); omega
  have hcount := p.countingSuccesses_log_bound hp W (I.image origin) hτ hstop
    (fun s hs => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      exact hstart i (hiN i hi))
    (fun s hs t ht hst => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      have hij : i < j := by
        rcases lt_trichotomy i j with hij | hij | hji
        · exact hij
        · subst j; omega
        · have := hlt j i hji (hiN i hi); omega
      exact hsep i j hij (hiN j hj))
    (fun s hs => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_filter.mp hi).2)
  rw [Finset.card_image_iff.mpr hinj] at hcount
  exact hcount

/-- The opportunity-count tail now follows from conditional access and the stated
information conditions. Those conditions still have to be established for active cells. -/
theorem opportunity_count_tail_of_access {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (W : Ω → Path d) (origin : Ω → ℕ → ℕ) (M τ : Ω → ℕ)
    (havailable : ∀ i, MeasurableSet[f i] (availableTrial M i))
    (hresolved : ∀ i, MeasurableSet[f (i + 1)]
      (availableTrial M i ∩ p.opportunitySuccess W origin i))
    (hτ : ∀ ω, 0 < τ ω) (hstop : ∀ ω, (τ ω : ℕ∞) ≤ shallowSpendingTime p.R (W ω))
    (hstart : ∀ ω i, i < M ω → origin ω i < τ ω ∧ W ω (origin ω i) ∈ p.enlargedBall)
    (hsep : ∀ ω i j, i < j → j < M ω →
      origin ω i + ⌈40 * p.r ^ 2⌉₊ ≤ origin ω j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (haccess : ∀ i (B : Set Ω), MeasurableSet[f i] B →
      ENNReal.ofReal α * μ (B ∩ availableTrial M i) ≤
        μ (B ∩ availableTrial M i ∩ p.opportunitySuccess W origin i))
    (N : ℕ) {u : ℝ}
    (hbudget : 2 * ((⌊2 * Real.log p.R ^ 3 + 1⌋₊ : ℝ) + u) ≤ α * N) :
    μ {ω | N ≤ M ω} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  apply stopped_trial_count_tail μ f M (p.opportunitySuccess W origin)
    havailable hresolved hα0 hα1 haccess N ⌊2 * Real.log p.R ^ 3 + 1⌋₊ _ hbudget
  intro ω hN
  have hcount := p.indexed_countingSuccesses_log_bound hp (W ω) (origin ω) N
    (hτ ω) (hstop ω) (fun i hi => hstart ω i (hi.trans_le hN))
    (fun i j hij hj => hsep ω i j hij (hj.trans_le hN))
  exact Nat.le_floor hcount.le

theorem opportunity_budget_log_cube {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    2 * ((⌊2 * Real.log p.R ^ 3 + 1⌋₊ : ℝ) + Real.log p.T ^ 3) ≤
      8 * Real.log p.T ^ 3 := by
  have hscales := p.admissible_scale_bounds hp
  have hR0 : 0 ≤ p.R := by unfold R; positivity
  have hR1 : 1 ≤ p.R := by nlinarith [hscales.2.2.2]
  have hT1 : 1 ≤ p.T := (Real.one_le_exp (by positivity : 0 ≤ (d : ℝ) ^ 3)).trans hp.2.1.le
  have hT0 : 0 ≤ p.T := by linarith
  have hsqrt : Real.sqrt p.T ≤ p.T := by
    nlinarith [Real.sq_sqrt hT0, Real.sqrt_nonneg p.T,
      mul_nonneg (sub_nonneg.mpr hT1) hT0]
  have hRT : p.R ≤ p.T := by unfold R; linarith
  have hlogR : 0 ≤ Real.log p.R := Real.log_nonneg hR1
  have hlog : Real.log p.R ^ 3 ≤ Real.log p.T ^ 3 :=
    pow_le_pow_left₀ hlogR (Real.log_le_log (by linarith) hRT) 3
  have hu : 1 ≤ Real.log p.T ^ 3 := one_le_pow₀ hscales.2.2.1
  have hf := Nat.floor_le (show 0 ≤ 2 * Real.log p.R ^ 3 + 1 by positivity)
  linarith

theorem opportunity_count_log_tail_of_access {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (W : Ω → Path d) (origin : Ω → ℕ → ℕ) (M τ : Ω → ℕ)
    (havailable : ∀ i, MeasurableSet[f i] (availableTrial M i))
    (hresolved : ∀ i, MeasurableSet[f (i + 1)]
      (availableTrial M i ∩ p.opportunitySuccess W origin i))
    (hτ : ∀ ω, 0 < τ ω) (hstop : ∀ ω, (τ ω : ℕ∞) ≤ shallowSpendingTime p.R (W ω))
    (hstart : ∀ ω i, i < M ω → origin ω i < τ ω ∧ W ω (origin ω i) ∈ p.enlargedBall)
    (hsep : ∀ ω i j, i < j → j < M ω →
      origin ω i + ⌈40 * p.r ^ 2⌉₊ ≤ origin ω j)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (haccess : ∀ i (B : Set Ω), MeasurableSet[f i] B →
      ENNReal.ofReal α * μ (B ∩ availableTrial M i) ≤
        μ (B ∩ availableTrial M i ∩ p.opportunitySuccess W origin i)) :
    μ {ω | ⌈8 * Real.log p.T ^ 3 / α⌉₊ ≤ M ω} ≤
      ENNReal.ofReal (Real.exp (-(Real.log p.T ^ 3))) := by
  apply p.opportunity_count_tail_of_access hp μ f W origin M τ havailable hresolved
    hτ hstop hstart hsep hα0.le hα1 haccess ⌈8 * Real.log p.T ^ 3 / α⌉₊
  apply (p.opportunity_budget_log_cube hp).trans
  have hceil := Nat.le_ceil (8 * Real.log p.T ^ 3 / α)
  have h := (div_le_iff₀ hα0).mp hceil
  simpa only [mul_comm] using h

end Capacity.Parameters
