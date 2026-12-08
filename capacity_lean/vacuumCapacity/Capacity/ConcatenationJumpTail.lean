import Capacity.PrefixConcatenation
import Capacity.GreedyPathLaw
import Capacity.FirstPoissonJump

/-! A one-step jump bound from the expressly strengthened concatenation.
Exact preservation of the actual prefix supplies the actual jump origin.
The fresh first-jump tail is derived from the original Poisson count law. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical
namespace Capacity

theorem PrefixConcatenationLaw.suffix_event_measure
    {d : ℕ} {law : Parameters.FreshLaw d} {start : Space d} {n : ℕ}
    {γ : Measure (Path d × Path d)} (hγ : PrefixConcatenationLaw law start n γ)
    [IsProbabilityMeasure (law start)] [IsProbabilityMeasure (law 0)]
    {E : Set (Path d)} (hE : MeasurableSet E) :
    γ (Prod.snd ⁻¹' E) = law 0 E := by
  let ν := (law start).map (freezePath n)
  let := Measure.isProbabilityMeasure_map (μ := law start) (measurable_freezePath n).aemeasurable
  have hm : Measurable (fun p : Path d × Path d ↦ (freezePath n p.1, p.2)) :=
    ((measurable_freezePath n).comp measurable_fst).prodMk measurable_snd
  have heq : γ (Prod.snd ⁻¹' E) = (ν.prod (law 0)) (univ ×ˢ E) := by
    rw [← hγ.prefix_suffix_law, Measure.map_apply hm (MeasurableSet.univ.prod hE)]
    congr 1
    ext p
    simp
  rw [heq, Measure.prod_prod, measure_univ, one_mul]

theorem PrefixConcatenationEstimate.jump_tail
    {d : ℕ} {law : Parameters.FreshLaw d} {H : ℕ} {ξ Cc cc a : ℝ}
    (hConcat : PrefixConcatenationEstimate law H ξ Cc cc)
    (start : Space d) [IsProbabilityMeasure (law start)] [IsProbabilityMeasure (law 0)]
    {n : ℕ} (hn : 1 ≤ n) (hnH : n + 1 ≤ H)
    (herror : ((n : ℝ) + (n + 1 : ℕ)) ^ (3 * ξ) ≤ a / 2) :
    law start {v | a < dist (v n) (v (n + 1))} ≤
      law 0 {v | a / 2 ≤ ‖v 1‖} +
        ENNReal.ofReal (Cc * Real.exp (-cc * Real.log (n : ℝ) ^ 2)) := by
  obtain ⟨γ, hγ, hbad⟩ := hConcat start n 1 hn hnH
  let E : Set (Path d) := {v | a / 2 ≤ ‖v 1‖}
  let F : Set (Path d) := {v | a < dist (v n) (v (n + 1))}
  let B : Set (Path d × Path d) :=
    prefixDiscrepancy n (n + 1) (fun k ↦ ((n : ℝ) + k) ^ (3 * ξ))
  have hEm : MeasurableSet E := measurableSet_le measurable_const (measurable_pi_apply 1).norm
  have hFm : MeasurableSet F :=
    measurableSet_lt measurable_const ((measurable_pi_apply n).dist (measurable_pi_apply (n + 1)))
  have hsub : Prod.fst ⁻¹' F ⊆ (Prod.snd ⁻¹' E) ∪ B := by
    intro p hp
    by_cases hB : p ∈ B
    · exact Or.inr hB
    apply Or.inl
    by_contra hE
    have hfresh : ‖p.2 1‖ < a / 2 := lt_of_not_ge hE
    have hclose : dist (p.1 (n + 1)) (p.1 n + p.2 1) ≤ a / 2 := by
      have h := le_of_not_gt (fun hf ↦ hB ⟨n + 1, le_rfl, hf⟩)
      rw [prefixJoin_eq_suffix n p (by omega : 1 ≤ 1)] at h
      exact h.trans herror
    have htri := dist_triangle (p.1 (n + 1)) (p.1 n + p.2 1) (p.1 n)
    have hd : dist (p.1 n + p.2 1) (p.1 n) = ‖p.2 1‖ := by simp [dist_eq_norm]
    rw [hd, dist_comm (p.1 (n + 1)) (p.1 n)] at htri
    change a < dist (p.1 n) (p.1 (n + 1)) at hp
    linarith
  calc
    _ = γ (Prod.fst ⁻¹' F) := by rw [← hγ.actual_law, Measure.map_apply measurable_fst hFm]
    _ ≤ γ ((Prod.snd ⁻¹' E) ∪ B) := measure_mono hsub
    _ ≤ γ (Prod.snd ⁻¹' E) + γ B := measure_union_le _ _
    _ ≤ _ := add_le_add (hγ.suffix_event_measure hEm).le hbad

theorem UnitPoissonCountLaw.fresh_first_jump_norm_tail
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (ρ : ℝ) :
    poissonGreedyLaw μ config 0 {v | ρ ≤ ‖v 1‖} =
      ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal)) := by
  rw [← (hProcess.greedyPath_hasLaw 0).measure_eq
    (measurableSet_le measurable_const (measurable_pi_apply 1).norm)]
  simpa only [dist_zero_left] using hProcess.first_greedy_jump_tail hd 0 ρ

end Capacity
