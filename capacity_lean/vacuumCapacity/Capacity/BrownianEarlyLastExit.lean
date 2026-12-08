import Capacity.BrownianCleanerCoupling
import Capacity.EarlyLastExit

/-! The early last-exit lower tail follows directly from the stated Brownian
comparison. Thickened H2 and any conditional access estimate are unnecessary
for this part of the lower-capacity argument. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal
namespace Capacity

universe u

theorem brownian_cleaner_early_lastExit_bound
    {d : ℕ} {law : Parameters.FreshLaw d} {H K J : ℕ}
    {ξ Cb cb varianceLo varianceHi c : ℝ}
    (hBrownian : BrownianCleanerEstimate.{u} law H ξ Cb cb varianceLo varianceHi)
    (hCb : 0 ≤ Cb) (hK : 1 ≤ K) (hKH : K ≤ H) (hKJ : K ≤ J)
    (hc : 0 < c)
    (herror : ((K : ℝ) + K) ^ (1 / 3 + 5 * ξ) ≤ c / 2)
    (A : Set (Space d)) (start : Space d) (hstart : start ∈ A) :
    (law start).real {v | lastExitWithin v (cthickening c A) J ≤ K} ≤
      4 * varianceHi * d * K / c ^ 2 +
        Cb * Real.exp (-cb * Real.log (K : ℝ) ^ 2) := by
  obtain ⟨q, _, hvHi, hbad⟩ := hBrownian start K hK hKH
  have hσ := q.sigma_pos
  let := q.probability
  let E := q.bad H (fun s ↦ ((K : ℝ) + s) ^ (1 / 3 + 5 * ξ))
  let F := {ω | ∃ s ∈ Icc (0 : ℝ≥0) (K : ℝ≥0), c / (2 * q.σ) ≤ ‖q.B s ω‖}
  let S : Set (Path d) := {v | lastExitWithin v (cthickening c A) J ≤ K}
  have hSm : MeasurableSet S :=
    measurableSet_Iic.preimage (measurable_lastExitWithin isClosed_cthickening.measurableSet J)
  have hsub : q.W ⁻¹' S ⊆ F ∪ E := by
    intro ω hω
    by_cases hE : ω ∈ E
    · exact Or.inr hE
    have hclose : dist (q.W ω K) (start + q.σ • q.B K ω) ≤ c / 2 := by
      apply le_trans (le_of_not_gt (fun h ↦ hE ⟨K, hKH, h⟩)) herror
    have hfar : c < dist (q.W ω K) start := by
      by_contra hn
      have hmem : q.W ω K ∈ cthickening c A :=
        mem_cthickening_of_dist_le _ _ c A hstart (le_of_not_gt hn)
      have hvisit := visit_lt_lastExitWithin hKJ hmem
      exact (not_lt_of_ge hω) hvisit
    have htri := dist_triangle (q.W ω K) (start + q.σ • q.B K ω) start
    have hdist : dist (start + q.σ • q.B K ω) start = q.σ * ‖q.B K ω‖ := by
      simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg q.sigma_pos.le]
    rw [hdist] at htri
    apply Or.inl
    refine ⟨K, ⟨zero_le, le_rfl⟩, ?_⟩
    apply (div_le_iff₀ (show 0 < 2 * q.σ by positivity)).mpr
    nlinarith
  have hF := euclidean_brownian_maximal_bound q.gaussian q.mean q.covariance
    q.continuous_paths q.brownian_measurable (K : ℝ≥0)
    (show 0 < c / (2 * q.σ) by positivity)
  have hFbound : q.μ.real F ≤ 4 * varianceHi * d * K / c ^ 2 := by
    apply hF.trans
    simp only [Fintype.card_fin, NNReal.coe_natCast]
    have hden : (d : ℝ) * K / (c / (2 * q.σ)) ^ 2 =
        (4 * (d : ℝ) * K / c ^ 2) * q.σ ^ 2 := by field_simp; ring
    rw [hden]
    calc
      _ ≤ (4 * (d : ℝ) * K / c ^ 2) * varianceHi :=
        mul_le_mul_of_nonneg_left hvHi (by positivity)
      _ = _ := by ring
  have hEbound : q.μ.real E ≤ Cb * Real.exp (-cb * Real.log (K : ℝ) ^ 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    simpa only [E, Measure.real,
      ENNReal.toReal_ofReal (mul_nonneg hCb (Real.exp_pos _).le)] using h
  calc
    _ = q.μ.real (q.W ⁻¹' S) := (q.actual_law.measureReal_eq hSm).symm
    _ ≤ q.μ.real (F ∪ E) := measureReal_mono hsub
    _ ≤ q.μ.real F + q.μ.real E := measureReal_union_le _ _
    _ ≤ _ := add_le_add hFbound hEbound

end Capacity
