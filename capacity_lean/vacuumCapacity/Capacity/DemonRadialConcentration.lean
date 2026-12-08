import Capacity.DemonRadialHistory
import Capacity.DemonConcentrationError

/-! Combining short-time concentration with the radial-H1 late bound.
The resulting restart estimate has no spatial H1 or abstract early-return
premise. Its local volumes and full-history growth still require geometric proofs. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity
namespace Demon

structure RadialHistoryGeometry {d : ℕ} (r : Record d) (n N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) : Prop where
  first_volume : volume (ball (r.2 n) ρ ∩ closure (history r n)) ≤ v
  larger_volume : volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (history r n)) ≤ V
  growth : ∀ s : ℝ, (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ s →
    volume (cthickening (Real.sqrt d) (history r n) ∩ ball (r.2 n) s) ≤
      ENNReal.ofReal (M * s ^ ((d : ℝ) / 2))

def radialConcentrationError (d N : ℕ) (ρ η M : ℝ) (v V : ℝ≥0∞) : ℝ≥0∞ :=
  v + (N - 1 : ℕ) * referenceVolumeError d η V + finiteComparisonError d N ρ +
    radialHistoryTail d N M

end Demon

theorem UnitPoissonCountLaw.demon_radial_failure_le_concentration
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 12 ≤ d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    (D : Set (Space d)) (r : Demon.Record d) (n : ℕ)
    {N H : ℕ} {ρ η M : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) ≤ T)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hgeometry : Demon.RadialHistoryGeometry r n N ρ M v V) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.couplingFailureTest D n (N + H)} ≤
      Demon.radialConcentrationError d N ρ η M v V +
        poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.domainExitTest D n (N + H)} := by
  exact (hProcess.demon_radial_failure_probability_le hd hH1 D r n
    hN hT hM hscale hgeometry.growth).trans (add_le_add
      (add_le_add (hProcess.demon_early_concentration_le_of_volumes (by omega) r n
        hN hρ hη hgeometry.first_volume hgeometry.larger_volume) le_rfl) le_rfl)

theorem UnitPoissonCountLaw.demon_radial_history_return_le_concentration
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 12 ≤ d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    (r : Demon.Record d) (n : ℕ) {N H : ℕ} {ρ η M : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) ≤ T)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hgeometry : Demon.RadialHistoryGeometry r n N ρ M v V) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n (N + H)} ≤
      Demon.radialConcentrationError d N ρ η M v V := by
  have h := hProcess.demon_radial_failure_le_concentration hd hH1 univ r n
    hN hT hρ hη hM hscale hgeometry
  simpa only [Demon.couplingFailureTest_univ, Demon.domainExitTest_univ, mem_empty_iff_false,
    Set.ofPred_false, measure_empty, add_zero] using h

theorem UnitPoissonCountLaw.demon_radial_failure_le_explicit
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 12 ≤ d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    (D : Set (Space d)) (r : Demon.Record d) (n : ℕ)
    {N H : ℕ} {ρ η σ M : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) ≤ T)
    (hρ : 0 < ρ) (hη : 0 < η) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hgeometry : Demon.RadialHistoryGeometry r n N ρ M v V)
    (hstart : r.2 n ∈ D) (hball : ball (r.2 n) (((N + H : ℕ) : ℝ) * σ) ⊆ D) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.couplingFailureTest D n (N + H)} ≤
      Demon.radialConcentrationError d N ρ η M v V + finiteComparisonError d (N + H) σ := by
  exact (hProcess.demon_radial_failure_le_concentration hd hH1 D r n hN hT
    hρ hη hM hscale hgeometry).trans (add_le_add le_rfl
      (hProcess.demon_domain_exit_explicit_le (by omega) D r n (N + H) hσ hstart hball))

theorem UnitPoissonCountLaw.demon_selected_disagreement_le_radial_concentration
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (τ : E × Ω → ℕ∞) (B : Set (E × Ω))
    (hB : ∀ n : ℕ, MeasurableSet[Demon.processInformation config π start n]
      (B ∩ {p | τ p = (n : ℕ∞)}))
    {N H : ℕ} {ρ η M : ℝ} {v V εD : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) ≤ T)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hgeometry : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      Demon.RadialHistoryGeometry (Demon.observation config π start n p).2 n N ρ M v V)
    (hexit : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      poissonGreedyLaw μ config 0 {w | ((Demon.observation config π start n p).2, w) ∈
        Demon.domainExitTest D n (N + H)} ≤ εD) :
    ((ν.prod μ).prod μ) {p | p.1 ∈ B ∧ ∃ n : ℕ,
      τ p.1 = (n : ℕ∞) ∧ ∃ k ≤ N + H,
        Demon.path (config p.1.2).1 π p.1.1 start (n + k) ≠
          Demon.freshSample config π start n p k} ≤
      (ν.prod μ) (B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)}) *
        (Demon.radialConcentrationError d N ρ η M v V + εD) := by
  apply hProcess.demon_selected_disagreement_le hc (by omega) ν π hD start τ (N + H) B hB
  intro n p hp ht
  exact (hProcess.demon_radial_failure_le_concentration hd hH1 D
    (Demon.observation config π start n p).2 n hN hT hρ hη hM hscale
    (hgeometry n p hp ht)).trans (add_le_add le_rfl (hexit n p hp ht))

theorem UnitPoissonCountLaw.demon_pair_failure_univ_le_radial_concentration
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 12 ≤ d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    (o : (E₁ × Demon.Record d) × (E₂ × Demon.Record d)) (n₁ n₂ : ℕ)
    {N H : ℕ} {ρ η M : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) ≤ T)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hgeometry₁ : Demon.RadialHistoryGeometry o.1.2 n₁ N ρ M v V)
    (hgeometry₂ : Demon.RadialHistoryGeometry o.2.2 n₂ N ρ M v V) :
    Demon.pairFailureProbability μ config univ n₁ univ n₂ (N + H) o ≤
      2 * Demon.radialConcentrationError d N ρ η M v V := by
  simp only [Demon.pairFailureProbability, Demon.couplingFailureTest_univ, two_mul]
  exact add_le_add
    (hProcess.demon_radial_history_return_le_concentration hd hH1 o.1.2 n₁ hN hT hρ hη hM hscale hgeometry₁)
    (hProcess.demon_radial_history_return_le_concentration hd hH1 o.2.2 n₂ hN hT hρ hη hM hscale hgeometry₂)

end Capacity
