import Capacity.DemonRestartError
import Capacity.GrowthClearance

/-! The H1 late-history bound for the demon's fresh restart, and the resulting
error decomposition into early history returns, a summable late tail, and
domain exit. The volume-growth assumption applies to the entire swept history. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem UnitPoissonCountLaw.shifted_origin_event
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (u : Space d)
    {B : Set (Path d)} (hB : MeasurableSet B) :
    poissonGreedyLaw μ config 0 {w | (fun k => u + w k) ∈ B} =
      poissonGreedyLaw μ config u B := by
  have hs : Measurable (fun w : Path d => fun k => u + w k) := by fun_prop
  have heq := congrFun hProcess.poissonGreedyLaw_eq_translatedFreshLaw u
  rw [heq]
  exact (Measure.map_apply hs hB).symm

theorem UnitPoissonCountLaw.demon_late_history_return_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (r : Demon.Record d) (n : ℕ) {N H : ℕ} {M : ℝ}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hmass : ∀ ρ : ℝ, Real.sqrt (N : ℝ) ≤ ρ →
      volume (cthickening (Real.sqrt d) (Demon.history r n) ∩ ball (r.2 n) ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    poissonGreedyLaw μ config 0 {w | ∃ i ∈ Finset.range H,
      r.2 n + w (i + N + 1) ∈ closure (Demon.history r n)} ≤
      (ENNReal.ofReal C * ENNReal.ofReal M * ENNReal.ofReal (growthClearanceCoefficient d 0)) *
        ENNReal.ofReal ((N : ℝ) ^ (1 - growthClearanceExponent d) /
          (growthClearanceExponent d - 1)) := by
  have : IsProbabilityMeasure (poissonGreedyLaw μ config (r.2 n)) :=
    hProcess.greedyLaw_isProbabilityMeasure (r.2 n)
  let A : Set (Path d) := {w | ∃ i ∈ Finset.range H,
    w (i + N + 1) ∈ closure (Demon.history r n)}
  have hA : MeasurableSet A := by
    have heq : A = ⋃ i ∈ Finset.range H,
        (fun w : Path d => w (i + N + 1)) ⁻¹' closure (Demon.history r n) := by
      ext w
      simp [A]
    rw [heq]
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ =>
      isClosed_closure.measurableSet.preimage (measurable_pi_apply _)))
  have h := hH1.late_growth_clearance_failure_le hd (r.2 n) (Demon.history r n)
    (b := 0) (by rfl) hM hN hT (by simpa using hscale) hmass
  have heq := hProcess.shifted_origin_event (r.2 n) hA
  change poissonGreedyLaw μ config 0 {w | (fun k => r.2 n + w k) ∈ A} ≤ _
  rw [heq]
  simpa only [A, zero_mul, cthickening_zero] using h

theorem UnitPoissonCountLaw.demon_failure_probability_le_of_growth
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 8 ≤ d)
    {T C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T C)
    (D : Set (Space d)) (r : Demon.Record d) (n : ℕ) {N H : ℕ} {M : ℝ}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T) (hM : 0 ≤ M)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hmass : ∀ ρ : ℝ, Real.sqrt (N : ℝ) ≤ ρ →
      volume (cthickening (Real.sqrt d) (Demon.history r n) ∩ ball (r.2 n) ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.couplingFailureTest D n (N + H)} ≤
      poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n N} +
      (ENNReal.ofReal C * ENNReal.ofReal M * ENNReal.ofReal (growthClearanceCoefficient d 0)) *
        ENNReal.ofReal ((N : ℝ) ^ (1 - growthClearanceExponent d) /
          (growthClearanceExponent d - 1)) +
      poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.domainExitTest D n (N + H)} := by
  let early : Set (Path d) := {w | (r, w) ∈ Demon.historyHitTest n N}
  let late : Set (Path d) := {w | ∃ i ∈ Finset.range H,
    r.2 n + w (i + N + 1) ∈ closure (Demon.history r n)}
  let outside : Set (Path d) := {w | (r, w) ∈ Demon.domainExitTest D n (N + H)}
  have hsub : {w | (r, w) ∈ Demon.couplingFailureTest D n (N + H)} ⊆
      (early ∪ late) ∪ outside := by
    intro w hw
    rcases hw with hh | hx
    · left
      obtain ⟨k, hk, hkH, hmem⟩ := hh
      by_cases hkN : k ≤ N
      · exact Or.inl ⟨k, hk, hkN, hmem⟩
      · right
        refine ⟨k - N - 1, Finset.mem_range.mpr (by omega), ?_⟩
        simpa only [show k - N - 1 + N + 1 = k by omega] using hmem
    · exact Or.inr hx
  calc
    _ ≤ poissonGreedyLaw μ config 0 ((early ∪ late) ∪ outside) := measure_mono hsub
    _ ≤ poissonGreedyLaw μ config 0 (early ∪ late) + poissonGreedyLaw μ config 0 outside :=
      measure_union_le _ _
    _ ≤ (poissonGreedyLaw μ config 0 early + poissonGreedyLaw μ config 0 late) +
        poissonGreedyLaw μ config 0 outside := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ _ := add_le_add
      (add_le_add le_rfl (hProcess.demon_late_history_return_le hd hH1 r n
        hN hT hM hscale hmass)) le_rfl

end Capacity
