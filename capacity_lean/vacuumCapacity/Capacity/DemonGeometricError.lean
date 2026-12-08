import Capacity.FinitePoissonExit
import Capacity.DemonSelectedError
import Capacity.DemonSampledStopping

/-! Explicit geometric inputs for history-avoidance coupling. The early term
uses local swept volume and the proved finite Poisson comparison; H1 supplies
the late term. These estimates do not assert that the geometric inputs hold
at a positive density of times. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

@[simp] theorem domainExitTest_univ {d : ℕ} (n H : ℕ) :
    domainExitTest (univ : Set (Space d)) n H = ∅ := by
  ext p
  simp [domainExitTest]

@[simp] theorem couplingFailureTest_univ {d : ℕ} (n H : ℕ) :
    couplingFailureTest (univ : Set (Space d)) n H = historyHitTest n H := by
  simp [couplingFailureTest]

/-- A finite-time history-return cost with no unknown probability term.
The local volume parameter is a geometric hypothesis, not an asserted bound. -/
def historyReturnError (d N : ℕ) (ρ C M : ℝ) (v : ℝ≥0∞) : ℝ≥0∞ :=
  v + finiteComparisonError d N ρ +
    (ENNReal.ofReal C * ENNReal.ofReal M * ENNReal.ofReal (growthClearanceCoefficient d 0)) *
      ENNReal.ofReal ((N : ℝ) ^ (1 - growthClearanceExponent d) /
        (growthClearanceExponent d - 1))

/-- Geometric conditions on the full saved history. No frequency or probability
bound for this predicate is part of its definition. -/
structure HistoryGeometry {d : ℕ} (r : Record d) (n N : ℕ) (ρ M : ℝ) (v : ℝ≥0∞) : Prop where
  local_volume : volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (history r n)) ≤ v
  growth : ∀ s : ℝ, Real.sqrt (N : ℝ) ≤ s →
    volume (cthickening (Real.sqrt d) (history r n) ∩ ball (r.2 n) s) ≤
      ENNReal.ofReal (M * s ^ ((d : ℝ) / 2))

end Demon

theorem UnitPoissonCountLaw.demon_domain_exit_explicit_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (D : Set (Space d)) (r : Demon.Record d) (n H : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hstart : r.2 n ∈ D) (hball : ball (r.2 n) ((H : ℝ) * ρ) ⊆ D) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.domainExitTest D n H} ≤
      finiteComparisonError d H ρ := by
  have hsub : {w | (r, w) ∈ Demon.domainExitTest D n H} ≤ᵐ[poissonGreedyLaw μ config 0]
      finiteJumpEvent H ρ := by
    filter_upwards [hProcess.greedyLaw_starts_ae 0] with w hw
    rintro ⟨k, hk, hout⟩
    by_contra hbad
    have hcap : ∀ j < H, dist (w j) (w (j + 1)) < ρ :=
      fun j hj => lt_of_not_ge (fun h => hbad ⟨j, hj, h⟩)
    apply hout
    by_cases hk0 : k = 0
    · simpa only [hk0, hw, add_zero] using hstart
    · apply hball
      rw [mem_ball]
      have hdist := path_dist_lt_of_strict_step_cap w (N := H) (k := k) hρ
        (by omega) (by omega) hcap
      simpa only [dist_eq_norm, hw, sub_zero, add_sub_cancel_left] using hdist
  exact (measure_mono_ae hsub).trans (hProcess.finite_jump_probability_le hd 0 H hρ)

theorem UnitPoissonCountLaw.demon_history_return_le_of_geometry
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (r : Demon.Record d) (n : ℕ) {N H : ℕ} {ρ M : ℝ} {v : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hlocal : volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (Demon.history r n)) ≤ v)
    (hmass : ∀ s : ℝ, Real.sqrt (N : ℝ) ≤ s →
      volume (cthickening (Real.sqrt d) (Demon.history r n) ∩ ball (r.2 n) s) ≤
        ENNReal.ofReal (M * s ^ ((d : ℝ) / 2))) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n (N + H)} ≤
      Demon.historyReturnError d N ρ C M v := by
  have h := hProcess.demon_failure_probability_le_of_growth hd hH1 univ r n
    hN hT hM hscale hmass
  simp only [Demon.couplingFailureTest_univ, Demon.domainExitTest_univ, mem_empty_iff_false,
    Set.ofPred_false, measure_empty, add_zero] at h
  exact h.trans (add_le_add
    ((hProcess.demon_early_history_explicit_le (by omega) r n N hρ).trans
      (add_le_add hlocal le_rfl)) le_rfl)

theorem UnitPoissonCountLaw.demon_failure_le_of_geometry
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (D : Set (Space d)) (r : Demon.Record d) (n : ℕ) {N H : ℕ} {ρ σ M : ℝ} {v : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T) (hρ : 0 < ρ) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hlocal : volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (Demon.history r n)) ≤ v)
    (hmass : ∀ s : ℝ, Real.sqrt (N : ℝ) ≤ s →
      volume (cthickening (Real.sqrt d) (Demon.history r n) ∩ ball (r.2 n) s) ≤
        ENNReal.ofReal (M * s ^ ((d : ℝ) / 2)))
    (hstart : r.2 n ∈ D) (hball : ball (r.2 n) (((N + H : ℕ) : ℝ) * σ) ⊆ D) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.couplingFailureTest D n (N + H)} ≤
      Demon.historyReturnError d N ρ C M v + finiteComparisonError d (N + H) σ := by
  exact (measure_union_le _ _).trans (add_le_add
    (hProcess.demon_history_return_le_of_geometry hd hH1 r n hN hT hρ hM hscale hlocal hmass)
    (hProcess.demon_domain_exit_explicit_le (by omega) D r n (N + H) hσ hstart hball))

/-- At a time selected from the actual observed history, all probability
premises in the single-restart estimate are replaced by geometric conditions. -/
theorem UnitPoissonCountLaw.demon_selected_disagreement_le_of_geometry
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (τ : E × Ω → ℕ∞) (B : Set (E × Ω))
    (hB : ∀ n : ℕ, MeasurableSet[Demon.processInformation config π start n]
      (B ∩ {p | τ p = (n : ℕ∞)}))
    {N H : ℕ} {ρ σ M : ℝ} {v : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T) (hρ : 0 < ρ) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hlocal : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      volume (ball ((Demon.observation config π start n p).2.2 n) ((N : ℝ) * ρ) ∩
        closure (Demon.history (Demon.observation config π start n p).2 n)) ≤ v)
    (hmass : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      ∀ s : ℝ, Real.sqrt (N : ℝ) ≤ s →
        volume (cthickening (Real.sqrt d)
          (Demon.history (Demon.observation config π start n p).2 n) ∩
            ball ((Demon.observation config π start n p).2.2 n) s) ≤
              ENNReal.ofReal (M * s ^ ((d : ℝ) / 2)))
    (hstart : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      (Demon.observation config π start n p).2.2 n ∈ D)
    (hball : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      ball ((Demon.observation config π start n p).2.2 n) (((N + H : ℕ) : ℝ) * σ) ⊆ D) :
    ((ν.prod μ).prod μ) {p | p.1 ∈ B ∧ ∃ n : ℕ,
      τ p.1 = (n : ℕ∞) ∧ ∃ k ≤ N + H,
        Demon.path (config p.1.2).1 π p.1.1 start (n + k) ≠
          Demon.freshSample config π start n p k} ≤
      (ν.prod μ) (B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)}) *
        (Demon.historyReturnError d N ρ C M v + finiteComparisonError d (N + H) σ) := by
  apply hProcess.demon_selected_disagreement_le hc (by omega) ν π hD start τ (N + H) B hB
  intro n p hp ht
  exact hProcess.demon_failure_le_of_geometry hd hH1 D (Demon.observation config π start n p).2 n
    hN hT hρ hσ hM hscale (hlocal n p hp ht) (hmass n p hp ht) (hstart n p hp ht) (hball n p hp ht)

/-- For an ordinary cleaner there is no domain-exit cost at any horizon. -/
theorem UnitPoissonCountLaw.demon_pair_failure_univ_le_of_geometry
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (o : (E₁ × Demon.Record d) × (E₂ × Demon.Record d)) (n₁ n₂ : ℕ)
    {N H : ℕ} {ρ M : ℝ} {v : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hlocal₁ : volume (ball (o.1.2.2 n₁) ((N : ℝ) * ρ) ∩
      closure (Demon.history o.1.2 n₁)) ≤ v)
    (hlocal₂ : volume (ball (o.2.2.2 n₂) ((N : ℝ) * ρ) ∩
      closure (Demon.history o.2.2 n₂)) ≤ v)
    (hmass₁ : ∀ s : ℝ, Real.sqrt (N : ℝ) ≤ s →
      volume (cthickening (Real.sqrt d) (Demon.history o.1.2 n₁) ∩ ball (o.1.2.2 n₁) s) ≤
        ENNReal.ofReal (M * s ^ ((d : ℝ) / 2)))
    (hmass₂ : ∀ s : ℝ, Real.sqrt (N : ℝ) ≤ s →
      volume (cthickening (Real.sqrt d) (Demon.history o.2.2 n₂) ∩ ball (o.2.2.2 n₂) s) ≤
        ENNReal.ofReal (M * s ^ ((d : ℝ) / 2))) :
    Demon.pairFailureProbability μ config univ n₁ univ n₂ (N + H) o ≤
      2 * Demon.historyReturnError d N ρ C M v := by
  simp only [Demon.pairFailureProbability, Demon.couplingFailureTest_univ, two_mul]
  exact add_le_add
    (hProcess.demon_history_return_le_of_geometry hd hH1 o.1.2 n₁
      hN hT hρ hM hscale hlocal₁ hmass₁)
    (hProcess.demon_history_return_le_of_geometry hd hH1 o.2.2 n₂
      hN hT hρ hM hscale hlocal₂ hmass₂)

end Capacity
