import Capacity.DemonEarlyConcentration
import Capacity.DemonGeometricError

/-! Combine the concentrated short-time bound with H1's late-history tail.
The small one-step swept volume and the larger mesoscopic volume are separate
geometric inputs. No frequency estimate for these conditions is asserted. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity
namespace Demon

structure ConcentrationHistoryGeometry {d : ℕ} (r : Record d) (n N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) : Prop where
  first_volume : volume (ball (r.2 n) ρ ∩ closure (history r n)) ≤ v
  larger_volume : volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (history r n)) ≤ V
  growth : ∀ s : ℝ, Real.sqrt (N : ℝ) ≤ s →
    volume (cthickening (Real.sqrt d) (history r n) ∩ ball (r.2 n) s) ≤
      ENNReal.ofReal (M * s ^ ((d : ℝ) / 2))

def concentrationHistoryError (d N : ℕ) (ρ η C M : ℝ) (v V : ℝ≥0∞) : ℝ≥0∞ :=
  historyReturnError d N ρ C M (v + (N - 1 : ℕ) * referenceVolumeError d η V)

end Demon

theorem UnitPoissonCountLaw.demon_early_concentration_le_of_volumes
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (r : Demon.Record d) (n : ℕ)
    {N : ℕ} (hN : 0 < N) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) {v V : ℝ≥0∞}
    (hfirst : volume (ball (r.2 n) ρ ∩ closure (Demon.history r n)) ≤ v)
    (hlarger : volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (Demon.history r n)) ≤ V) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n N} ≤
      v + (N - 1 : ℕ) * referenceVolumeError d η V + finiteComparisonError d N ρ :=
  (hProcess.demon_early_history_concentration_le hd r n hN hρ hη).trans
    (add_le_add (add_le_add hfirst (mul_le_mul' le_rfl (referenceVolumeError_mono d η hlarger))) le_rfl)

theorem UnitPoissonCountLaw.demon_history_return_le_concentration
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (r : Demon.Record d) (n : ℕ) {N H : ℕ} {ρ η M : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T) (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hgeometry : Demon.ConcentrationHistoryGeometry r n N ρ M v V) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n (N + H)} ≤
      Demon.concentrationHistoryError d N ρ η C M v V := by
  have h := hProcess.demon_failure_probability_le_of_growth hd hH1 univ r n
    hN hT hM hscale hgeometry.growth
  simp only [Demon.couplingFailureTest_univ, Demon.domainExitTest_univ, mem_empty_iff_false,
    Set.ofPred_false, measure_empty, add_zero] at h
  exact h.trans (add_le_add (hProcess.demon_early_concentration_le_of_volumes (by omega) r n
    hN hρ hη hgeometry.first_volume hgeometry.larger_volume) le_rfl)

theorem UnitPoissonCountLaw.demon_failure_le_concentration
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (D : Set (Space d)) (r : Demon.Record d) (n : ℕ)
    {N H : ℕ} {ρ η σ M : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T)
    (hρ : 0 < ρ) (hη : 0 < η) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hgeometry : Demon.ConcentrationHistoryGeometry r n N ρ M v V)
    (hstart : r.2 n ∈ D) (hball : ball (r.2 n) (((N + H : ℕ) : ℝ) * σ) ⊆ D) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.couplingFailureTest D n (N + H)} ≤
      Demon.concentrationHistoryError d N ρ η C M v V + finiteComparisonError d (N + H) σ := by
  exact (measure_union_le _ _).trans (add_le_add
    (hProcess.demon_history_return_le_concentration hd hH1 r n hN hT hρ hη hM hscale hgeometry)
    (hProcess.demon_domain_exit_explicit_le (by omega) D r n (N + H) hσ hstart hball))

/-- The improved geometric bound applies at an unbounded time selected from
the actual demon's observed history, with the original configuration kept. -/
theorem UnitPoissonCountLaw.demon_selected_disagreement_le_concentration
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (τ : E × Ω → ℕ∞) (B : Set (E × Ω))
    (hB : ∀ n : ℕ, MeasurableSet[Demon.processInformation config π start n]
      (B ∩ {p | τ p = (n : ℕ∞)}))
    {N H : ℕ} {ρ η σ M : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T)
    (hρ : 0 < ρ) (hη : 0 < η) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hgeometry : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      Demon.ConcentrationHistoryGeometry (Demon.observation config π start n p).2 n N ρ M v V)
    (hstart : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      (Demon.observation config π start n p).2.2 n ∈ D)
    (hball : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      ball ((Demon.observation config π start n p).2.2 n) (((N + H : ℕ) : ℝ) * σ) ⊆ D) :
    ((ν.prod μ).prod μ) {p | p.1 ∈ B ∧ ∃ n : ℕ,
      τ p.1 = (n : ℕ∞) ∧ ∃ k ≤ N + H,
        Demon.path (config p.1.2).1 π p.1.1 start (n + k) ≠
          Demon.freshSample config π start n p k} ≤
      (ν.prod μ) (B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)}) *
        (Demon.concentrationHistoryError d N ρ η C M v V + finiteComparisonError d (N + H) σ) := by
  apply hProcess.demon_selected_disagreement_le hc (by omega) ν π hD start τ (N + H) B hB
  intro n p hp ht
  exact hProcess.demon_failure_le_concentration hd hH1 D (Demon.observation config π start n p).2 n
    hN hT hρ hη hσ hM hscale (hgeometry n p hp ht) (hstart n p hp ht) (hball n p hp ht)

theorem UnitPoissonCountLaw.demon_pair_failure_univ_le_concentration
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (o : (E₁ × Demon.Record d) × (E₂ × Demon.Record d)) (n₁ n₂ : ℕ)
    {N H : ℕ} {ρ η M : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T) (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hgeometry₁ : Demon.ConcentrationHistoryGeometry o.1.2 n₁ N ρ M v V)
    (hgeometry₂ : Demon.ConcentrationHistoryGeometry o.2.2 n₂ N ρ M v V) :
    Demon.pairFailureProbability μ config univ n₁ univ n₂ (N + H) o ≤
      2 * Demon.concentrationHistoryError d N ρ η C M v V := by
  simp only [Demon.pairFailureProbability, Demon.couplingFailureTest_univ, two_mul]
  exact add_le_add
    (hProcess.demon_history_return_le_concentration hd hH1 o.1.2 n₁ hN hT hρ hη hM hscale hgeometry₁)
    (hProcess.demon_history_return_le_concentration hd hH1 o.2.2 n₂ hN hT hρ hη hM hscale hgeometry₂)

end Capacity
