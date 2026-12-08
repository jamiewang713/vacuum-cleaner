import Capacity.TruncatedIsotropicMoments
import Capacity.PoissonNullSets

/-! Nondegeneracy needed to normalize the truncated endpoints in KMT.
This proves existence of a sufficiently large truncation radius, not the
uniform variance bounds or the prescribed radius in once.pdf, Section 4.1.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal RealInnerProductSpace

namespace Capacity

theorem bounded_isotropic_secondMoment_pos {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (hrot : ∀ T : Space d ≃ₗᵢ[ℝ] Space d, ν.map T = ν)
    {R : ℝ} (hbound : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (i₀ : Fin d)
    (hnonzero : ¬ ∀ᵐ y ∂ν, y = 0) : 0 < ∫ y, (y i₀) ^ 2 ∂ν := by
  by_contra h
  have hzero : (∫ y, (y i₀) ^ 2 ∂ν) = 0 :=
    le_antisymm (le_of_not_gt h) (integral_nonneg fun _ => sq_nonneg _)
  apply hnonzero
  have hcoord (i : Fin d) : ∀ᵐ y ∂ν, y i = 0 := by
    have hLp : MemLp (fun y : Space d => y i) 2 ν := by
      apply MemLp.of_bound (by fun_prop) R
      filter_upwards [hbound] with y hy
      exact (PiLp.norm_apply_le y i).trans hy
    have hprod : Integrable (fun y : Space d => y i * y i) ν := hLp.integrable_mul hLp
    have hint : Integrable (fun y : Space d => (y i) ^ 2) ν := by
      simpa only [pow_two] using hprod
    have heq : (∫ y : Space d, (y i) ^ 2 ∂ν) = ∫ y, (y i₀) ^ 2 ∂ν := by
      simpa [EuclideanSpace.inner_single_left] using
        isotropic_integral_inner_pow_eq ν hrot
          (a := EuclideanSpace.single i (1 : ℝ))
          (b := EuclideanSpace.single i₀ (1 : ℝ)) (by simp) 2
    have hae := (integral_eq_zero_iff_of_nonneg (fun y : Space d => sq_nonneg (y i)) hint).mp
      (heq.trans hzero)
    filter_upwards [hae] with y hy
    simpa only [Pi.zero_apply, sq_eq_zero_iff] using hy
  filter_upwards [ae_all_iff.mpr hcoord] with y hy
  ext i
  exact hy i

theorem exists_positive_truncated_secondMoment {d : ℕ} (ν : Measure (Path d))
    [IsProbabilityMeasure ν]
    (hrot : ∀ T : Space d ≃ₗᵢ[ℝ] Space d, ν.map (fun w t => T (w t)) = ν)
    (m : ℕ) (i₀ : Fin d) (hnonzero : ¬ ∀ᵐ w ∂ν, w m = 0) :
    ∃ R : ℝ, 0 < R ∧ 0 < ∫ y, (y i₀) ^ 2 ∂truncatedEndpointLaw ν m R := by
  by_contra h
  push Not at h
  have htrunc (n : ℕ) : ∀ᵐ w ∂ν, truncatedEndpoint m (n + 1 : ℝ) w = 0 := by
    have ha : ∀ᵐ y ∂truncatedEndpointLaw ν m (n + 1 : ℝ), y = 0 := by
      by_contra ha
      exact (not_lt_of_ge (h _ (by positivity)))
        (bounded_isotropic_secondMoment_pos _ (truncatedEndpointLaw_isometry ν hrot m _)
          (truncatedEndpointLaw_bounded ν m (by positivity)) i₀ ha)
    exact (ae_map_iff (measurable_truncatedEndpoint m (n + 1 : ℝ)).aemeasurable
      (measurableSet_eq_fun measurable_id measurable_const)).mp ha
  apply hnonzero
  filter_upwards [ae_all_iff.mpr htrunc] with w hw
  obtain ⟨n, hn⟩ := exists_nat_gt ‖w m‖
  have hb : ‖w m‖ ≤ (n : ℝ) + 1 := by linarith
  simpa only [truncatedEndpoint, truncateVector, if_pos hb] using hw n

theorem UnitPoissonCountLaw.exists_positive_truncated_secondMoment
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {m : ℕ} (hm : 0 < m) (i₀ : Fin d) :
    ∃ R : ℝ, 0 < R ∧
      0 < ∫ y, (y i₀) ^ 2 ∂truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R := by
  let := hProcess.isProbabilityMeasure
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  have : Nonempty (Fin d) := ⟨i₀⟩
  apply Capacity.exists_positive_truncated_secondMoment _
    (fun T => by simpa using hProcess.poissonGreedyLaw_isometry hd T 0) m i₀
  intro ha
  have ha' := (ae_map_iff (hProcess.greedyPath_aemeasurable 0)
    (measurableSet_eq_fun (measurable_pi_apply m) measurable_const)).mp ha
  have hn := hProcess.greedyPath_avoids_null_set_ae hd (fun _ => 0)
    (measurableSet_singleton (0 : Space d)) (by simp)
  have hfalse : ∀ᵐ ω ∂μ, False := by
    filter_upwards [ha', hn] with ω hω hnω
    exact hnω (m - 1) (by simpa only [Nat.sub_add_cancel hm, mem_singleton_iff] using hω)
  simpa using ae_iff.mp hfalse

/-- The scalar normalization in KMT can be chosen, not postulated.
No horizon-uniform lower or upper bound on this scalar is asserted. -/
theorem exists_truncatedBlock_normalization {d : ℕ} (ν : Measure (Path d))
    (m : ℕ) (hm : 0 < m) (i₀ : Fin d) {R : ℝ}
    (hv : 0 < ∫ y, (y i₀) ^ 2 ∂truncatedEndpointLaw ν m R) :
    ∃ σ : ℝ, 0 < σ ∧
      σ ^ 2 * m = ∫ y, (y i₀) ^ 2 ∂truncatedEndpointLaw ν m R := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨Real.sqrt ((∫ y, (y i₀) ^ 2 ∂truncatedEndpointLaw ν m R) / m),
    Real.sqrt_pos_of_pos (div_pos hv hmR), ?_⟩
  rw [Real.sq_sqrt (div_pos hv hmR).le, div_mul_cancel₀ _ hmR.ne']

end Capacity
