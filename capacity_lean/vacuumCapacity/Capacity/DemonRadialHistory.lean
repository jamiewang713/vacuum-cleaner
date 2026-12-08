import Capacity.RadialReturnBound
import Capacity.DemonSelectedError

/-! The actual demon restart coupling with the radial H1 from main.tex.
The late term is derived here; early returns, domain exit, and full-history
volume growth remain explicit geometric hypotheses. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem cthickening_preimage_add {d : ℕ} (u : Space d) (s : ℝ) (A : Set (Space d)) :
    cthickening s ((fun z => u + z) ⁻¹' A) = (fun z => u + z) ⁻¹' cthickening s A := by
  have hiso : Isometry (fun z : Space d => u + z) :=
    Isometry.of_dist_eq (fun x y => by simp [dist_eq_norm])
  have himg : (fun z => u + z) '' ((fun z => u + z) ⁻¹' A) = A :=
    image_preimage_eq A (fun z => ⟨z - u, by abel⟩)
  ext z
  have heq := infEDist_image (x := z) (t := (fun z => u + z) ⁻¹' A) hiso
  rw [himg] at heq
  change infEDist z ((fun z => u + z) ⁻¹' A) ≤ ENNReal.ofReal s ↔
    infEDist (u + z) A ≤ ENNReal.ofReal s
  rw [heq]

theorem thickened_volume_preimage_add {d : ℕ} (u : Space d) (s ρ : ℝ)
    (A : Set (Space d)) :
    volume (cthickening s ((fun z => u + z) ⁻¹' A) ∩ ball 0 ρ) =
      volume (cthickening s A ∩ ball u ρ) := by
  have hball : (fun z : Space d => u + z) ⁻¹' ball u ρ = ball 0 ρ := by
    ext z
    simp [mem_ball, dist_eq_norm]
  rw [cthickening_preimage_add, ← hball, ← preimage_inter, measure_preimage_add]

def radialHistoryTail (d N : ℕ) (M : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((N : ℝ) ^ (-9 : ℝ) / 9) +
    ENNReal.ofReal (radialReturnCoefficient d * M *
      ((N : ℝ) ^ (1 - radialReturnExponent d) / (radialReturnExponent d - 1)))

theorem UnitPoissonCountLaw.demon_radial_late_history_return_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 12 ≤ d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    (r : Demon.Record d) (n : ℕ) {N H : ℕ} {M : ℝ}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) ≤ T) (hM : 0 ≤ M)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hmass : ∀ ρ : ℝ, (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ ρ →
      volume (cthickening (Real.sqrt d) (Demon.history r n) ∩ ball (r.2 n) ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    poissonGreedyLaw μ config 0 {w | ∃ i ∈ Finset.range H,
      r.2 n + w (i + N + 1) ∈ closure (Demon.history r n)} ≤ radialHistoryTail d N M := by
  let A := (fun z => r.2 n + z) ⁻¹' Demon.history r n
  have hmassA : ∀ ρ : ℝ, (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ ρ →
      volume (cthickening (Real.sqrt d) A ∩ ball 0 ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2)) := by
    intro ρ hρ
    rw [thickened_volume_preimage_add]
    exact hmass ρ hρ
  have h := hProcess.radialH1_late_return_le hd hH1 A hN hT hM hscale hmassA
  have hclosure : closure A = (fun z => r.2 n + z) ⁻¹' closure (Demon.history r n) := by
    simpa only [cthickening_zero] using cthickening_preimage_add (r.2 n) 0 (Demon.history r n)
  rw [hclosure] at h
  exact h

theorem UnitPoissonCountLaw.demon_radial_failure_probability_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 12 ≤ d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    (D : Set (Space d)) (r : Demon.Record d) (n : ℕ) {N H : ℕ} {M : ℝ}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) ≤ T) (hM : 0 ≤ M)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hmass : ∀ ρ : ℝ, (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ ρ →
      volume (cthickening (Real.sqrt d) (Demon.history r n) ∩ ball (r.2 n) ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.couplingFailureTest D n (N + H)} ≤
      poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n N} +
      radialHistoryTail d N M +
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
    _ ≤ _ := add_le_add (add_le_add le_rfl
      (hProcess.demon_radial_late_history_return_le hd hH1 r n hN hT hM hscale hmass)) le_rfl

/-- A genuine selected-time coupling estimate with the sketch's radial H1.
There is no deterministic upper bound on the selected time or saved history. -/
theorem UnitPoissonCountLaw.demon_selected_disagreement_le_of_radial_growth
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (τ : E × Ω → ℕ∞) (B : Set (E × Ω))
    (hB : ∀ n : ℕ, MeasurableSet[Demon.processInformation config π start n]
      (B ∩ {p | τ p = (n : ℕ∞)}))
    {N H : ℕ} {M : ℝ} {ε₀ εD : ℝ≥0∞}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) ≤ T) (hM : 0 ≤ M)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hmass : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      ∀ ρ : ℝ, (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ ρ →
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
        (ε₀ + radialHistoryTail d N M + εD) := by
  apply hProcess.demon_selected_disagreement_le hc (by omega) ν π hD start τ (N + H) B hB
  intro n p hp ht
  exact (hProcess.demon_radial_failure_probability_le hd hH1 D
    (Demon.observation config π start n p).2 n hN hT hM hscale (hmass n p hp ht)).trans
      (add_le_add (add_le_add (hearly n p hp ht) le_rfl) (hexit n p hp ht))

end Capacity
