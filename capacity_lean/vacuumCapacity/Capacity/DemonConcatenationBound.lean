import Capacity.DemonAttemptSchedule
import Capacity.CouplingDiscrepancy

/-! A conditional finite-horizon discrepancy estimate for two actual sampled
demon paths. The three error terms are repeated coupling failure, missing
joint good windows, and large endpoint jumps. No unit-jump assumption is used. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

variable {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
  {D₁ D₂ : Set (Space d)}

def pairDifference (config : Ω → Configuration d)
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ : ℕ)
    (p : PairSample d E₁ E₂ Ω) (t : ℕ) : Space d :=
  samplePath config π₁ n₁ p.1.1 p.2 t - samplePath config π₂ n₂ p.1.2 p.2 t

def pairJumpBound (config : Ω → Configuration d)
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ T : ℕ)
    (J : ℝ) (p : PairSample d E₁ E₂ Ω) : Prop :=
  ∀ k < T,
    dist (samplePath config π₁ n₁ p.1.1 p.2 k) (samplePath config π₁ n₁ p.1.1 p.2 (k + 1)) ≤ J ∧
    dist (samplePath config π₂ n₂ p.1.2 p.2 k) (samplePath config π₂ n₂ p.1.2 p.2 (k + 1)) ≤ J

def pairIncrementDiscrepancy (config : Ω → Configuration d)
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ T : ℕ) (b : ℝ) :
    Set (PairSample d E₁ E₂ Ω) :=
  {p | ∃ t ≤ T, b < dist (pairDifference config π₁ n₁ π₂ n₂ p t)
    (pairDifference config π₁ n₁ π₂ n₂ p 0)}

theorem pairDifference_const_of_agreement (config : Ω → Configuration d)
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ : ℕ)
    (p : PairSample d E₁ E₂ Ω) (s t : ℕ)
    (h : p ∉ pairDisagreement config π₁ n₁ π₂ n₂ s t) :
    pairDifference config π₁ n₁ π₂ n₂ p t = pairDifference config π₁ n₁ π₂ n₂ p s := by
  have heq : samplePath config π₁ n₁ p.1.1 p.2 t - samplePath config π₁ n₁ p.1.1 p.2 s =
      samplePath config π₂ n₂ p.1.2 p.2 t - samplePath config π₂ n₂ p.1.2 p.2 s := not_not.mp h
  unfold pairDifference
  calc
    _ = (samplePath config π₁ n₁ p.1.1 p.2 t - samplePath config π₁ n₁ p.1.1 p.2 s) -
        (samplePath config π₂ n₂ p.1.2 p.2 t - samplePath config π₂ n₂ p.1.2 p.2 s) +
        (samplePath config π₁ n₁ p.1.1 p.2 s - samplePath config π₂ n₂ p.1.2 p.2 s) := by abel
    _ = _ := by rw [heq]; simp

theorem pairDifference_step_le (config : Ω → Configuration d)
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ T : ℕ)
    (J : ℝ) (p : PairSample d E₁ E₂ Ω) (hjump : pairJumpBound config π₁ n₁ π₂ n₂ T J p)
    (k : ℕ) (hk : k < T) :
    dist (pairDifference config π₁ n₁ π₂ n₂ p k)
      (pairDifference config π₁ n₁ π₂ n₂ p (k + 1)) ≤ 2 * J := by
  obtain ⟨h₁, h₂⟩ := hjump k hk
  unfold pairDifference
  rw [dist_eq_norm] at h₁ h₂ ⊢
  calc
    _ = ‖(samplePath config π₁ n₁ p.1.1 p.2 k - samplePath config π₁ n₁ p.1.1 p.2 (k + 1)) -
        (samplePath config π₂ n₂ p.1.2 p.2 k - samplePath config π₂ n₂ p.1.2 p.2 (k + 1))‖ := by
      congr 1; abel
    _ ≤ _ + _ := norm_sub_le _ _
    _ ≤ J + J := add_le_add h₁ h₂
    _ = 2 * J := by ring

theorem pairIncrementDiscrepancy_subset (config : Ω → Configuration d)
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ T L N : ℕ)
    (G : ℕ → Set (PairSample d E₁ E₂ Ω)) (J : ℝ) (hJ : 0 ≤ J) :
    pairIncrementDiscrepancy config π₁ n₁ π₂ n₂ T (2 * J * (N + 1) * (L + 1)) ⊆
      {p | pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G (fun _ => 0) N p ≤ T} ∪
        {p | ¬ HasGoodWindows G L T p} ∪ {p | ¬ pairJumpBound config π₁ n₁ π₂ n₂ T J p} := by
  intro p hp
  by_cases hcount : pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G (fun _ => 0) N p ≤ T
  · exact Or.inl (Or.inl hcount)
  by_cases hwin : HasGoodWindows G L T p
  · by_cases hjump : pairJumpBound config π₁ n₁ π₂ n₂ T J p
    · obtain ⟨t, htT, ht⟩ := hp
      have h := couplingAttemptTime_discrepancy_le G (pairDisagreement config π₁ n₁ π₂ n₂)
        (fun _ => 0) p (pairDifference config π₁ n₁ π₂ n₂ p)
        (fun s t _ => pairDifference_const_of_agreement config π₁ n₁ π₂ n₂ p s t)
        rfl (mul_nonneg (by norm_num) hJ) hwin
        (pairDifference_step_le config π₁ n₁ π₂ n₂ T J p hjump) N t htT
        ((WithTop.coe_le_coe.mpr htT).trans_lt (lt_of_not_ge hcount))
      have hb : ((N + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * (2 * J) =
          2 * J * (N + 1) * (L + 1) := by push_cast; ring
      rw [hb] at h
      exact False.elim ((not_lt_of_ge h) ht)
    · exact Or.inr hjump
  · exact Or.inl (Or.inr hwin)

end Demon

/-- The once-style retry argument with the missing geometric inputs exposed
as their actual bad-event probabilities. -/
theorem UnitPoissonCountLaw.demon_concatenation_error_le
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ T L : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsProbabilityMeasure σ]
    (G : ℕ → Set (Demon.PairSample d E₁ E₂ Ω))
    (hG : ∀ t, MeasurableSet[noiseFiltration t] (G t))
    (q : ℝ≥0∞)
    (hsmall : ∀ t p, t ≤ T → p ∈ G t →
      Demon.pairFailureProbability μ config D₁ (n₁ + t) D₂ (n₂ + t) T
        (noiseRun (Demon.pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t) ≤ q)
    (J : ℝ) (hJ : 0 ≤ J) (N : ℕ) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
      (Demon.pairIncrementDiscrepancy config π₁ n₁ π₂ n₂ T (2 * J * (N + 1) * (L + 1))) ≤
      q ^ N + (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) {p | ¬ HasGoodWindows G L T p} +
        (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
          {p | ¬ Demon.pairJumpBound config π₁ n₁ π₂ n₂ T J p} := by
  let M := σ.prod (Measure.infinitePi (fun _ : ℕ => μ))
  let A := {p | Demon.pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G (fun _ => 0) N p ≤ T}
  let B := {p | ¬ HasGoodWindows G L T p}
  let C := {p | ¬ Demon.pairJumpBound config π₁ n₁ π₂ n₂ T J p}
  have hcount : M A ≤ q ^ N := hProcess.demon_attempt_count_le hc hd π₁ hD₁ n₁ π₂ hD₂ n₂ T
    σ G hG (fun _ => 0) (isStoppingTime_const noiseFiltration 0) q hsmall N
  calc
    _ ≤ M (A ∪ B ∪ C) := measure_mono (Demon.pairIncrementDiscrepancy_subset config π₁ n₁ π₂ n₂ T L N G J hJ)
    _ ≤ M (A ∪ B) + M C := measure_union_le _ _
    _ ≤ (M A + M B) + M C := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hcount le_rfl) le_rfl

end Capacity
