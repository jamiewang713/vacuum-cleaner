import Capacity.BrownianEarlyLastExit

/-! A single initial Brownian comparison controls all jumps in the initial
block; no union of its coupling failure over individual times is taken. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal
namespace Capacity
universe u

theorem brownian_initial_long_jump_bound
    {d : ℕ} {law : Parameters.FreshLaw d} {H K : ℕ}
    {ξ Cb cb varianceLo varianceHi a : ℝ}
    (hBrownian : BrownianCleanerEstimate.{u} law H ξ Cb cb varianceLo varianceHi)
    (hCb : 0 ≤ Cb) (hK : 1 ≤ K) (hKH : K ≤ H) (ha : 0 < a)
    (herror : ∀ k : ℕ, k ≤ K → ((K : ℝ) + k) ^ (1 / 3 + 5 * ξ) ≤ a / 4)
    (start : Space d) :
    (law start).real {v | ∃ n < K, a < dist (v n) (v (n + 1))} ≤
      16 * varianceHi * d * K / a ^ 2 +
        Cb * Real.exp (-cb * Real.log (K : ℝ) ^ 2) := by
  obtain ⟨q, _, hvHi, hbad⟩ := hBrownian start K hK hKH
  have hσ := q.sigma_pos
  let := q.probability
  let E := q.bad H (fun s ↦ ((K : ℝ) + s) ^ (1 / 3 + 5 * ξ))
  let F := {ω | ∃ s ∈ Icc (0 : ℝ≥0) (K : ℝ≥0), a / (4 * q.σ) ≤ ‖q.B s ω‖}
  let S : Set (Path d) := {v | ∃ n < K, a < dist (v n) (v (n + 1))}
  have hSm : MeasurableSet S := by
    unfold S
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion (fun n ↦ (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply n).dist (measurable_pi_apply (n + 1)))))
  have hsub : q.W ⁻¹' S ⊆ F ∪ E := by
    rintro ω ⟨n, hn, hjump⟩
    by_contra h
    have hF : ω ∉ F := fun hh ↦ h (Or.inl hh)
    have hE : ω ∉ E := fun hh ↦ h (Or.inr hh)
    have hdisp (k : ℕ) (hk : k ≤ K) : dist (q.W ω k) start ≤ a / 2 := by
      have hclose : dist (q.W ω k) (start + q.σ • q.B k ω) ≤ a / 4 :=
        (le_of_not_gt (fun hh ↦ hE ⟨k, hk.trans hKH, hh⟩)).trans (herror k hk)
      have hsmall : ‖q.B k ω‖ < a / (4 * q.σ) :=
        lt_of_not_ge (fun hh ↦ hF ⟨k, ⟨zero_le, by exact_mod_cast hk⟩, hh⟩)
      have hb := (lt_div_iff₀ (show 0 < 4 * q.σ by positivity)).mp hsmall
      have ht := dist_triangle (q.W ω k) (start + q.σ • q.B k ω) start
      have he : dist (start + q.σ • q.B k ω) start = q.σ * ‖q.B k ω‖ := by
        simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg hσ.le]
      rw [he] at ht
      nlinarith
    have hleft := hdisp n (by omega)
    have hright := hdisp (n + 1) (by omega)
    have ht := dist_triangle (q.W ω n) start (q.W ω (n + 1))
    rw [dist_comm start] at ht
    linarith
  have hF := euclidean_brownian_maximal_bound q.gaussian q.mean q.covariance
    q.continuous_paths q.brownian_measurable (K : ℝ≥0)
    (show 0 < a / (4 * q.σ) by positivity)
  have hFbound : q.μ.real F ≤ 16 * varianceHi * d * K / a ^ 2 := by
    apply hF.trans
    simp only [Fintype.card_fin, NNReal.coe_natCast]
    calc
      _ = (16 * (d : ℝ) * K / a ^ 2) * q.σ ^ 2 := by field_simp; ring
      _ ≤ (16 * (d : ℝ) * K / a ^ 2) * varianceHi :=
        mul_le_mul_of_nonneg_left hvHi (by positivity)
      _ = _ := by ring
  have hEbound : q.μ.real E ≤ Cb * Real.exp (-cb * Real.log (K : ℝ) ^ 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    simpa only [E, Measure.real, ENNReal.toReal_ofReal (mul_nonneg hCb (Real.exp_pos _).le)] using h
  calc
    _ = q.μ.real (q.W ⁻¹' S) := (q.actual_law.measureReal_eq hSm).symm
    _ ≤ q.μ.real (F ∪ E) := measureReal_mono hsub
    _ ≤ q.μ.real F + q.μ.real E := measureReal_union_le _ _
    _ ≤ _ := add_le_add hFbound hEbound

end Capacity
