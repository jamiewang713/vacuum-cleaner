import Capacity.BrownianMotionData
import Capacity.BrownianFamilyShift
import Mathlib.Probability.Moments.SubGaussian

/-! Exponential oscillation bounds at the cleaner's integer observation
times, derived from the Gaussian law. Constants retain their dimension
dependence. No oscillation estimate is an external hypothesis. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity

theorem gaussianReal_subgaussian (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by rw [mgf_gaussianReal (μ := 0) (v := v) (by simp)]; simp

theorem subgaussian_abs_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasSubgaussianMGF X v P) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < |X ω|} ≤ 2 * Real.exp (-(r ^ 2 / (2 * v))) := by
  have hsub : {ω | r < |X ω|} ⊆ {ω | r ≤ X ω} ∪ {ω | r ≤ -X ω} := by
    intro ω hω
    change r < |X ω| at hω
    rcases lt_abs.mp hω with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have h₁ := hX.measure_ge_le hr
  have h₂ := hX.neg.measure_ge_le hr
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
    change P.real {ω | r ≤ X ω} + P.real {ω | r ≤ -X ω} ≤ _
    dsimp only [Pi.neg_apply] at h₂
    rw [neg_div] at h₁ h₂
    linarith))

theorem exists_large_coordinate {d : ℕ} (hd : 0 < d) {y : Space d} {q : ℝ}
    (hq : 0 ≤ q) (hy : q < ‖y‖) : ∃ i : Fin d, q / d < |y i| := by
  by_contra h
  push Not at h
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hsq : ‖y‖ ^ 2 ≤ (d : ℝ) * (q / d) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, (q / d) ^ 2 := Finset.sum_le_sum (fun i _ => by
        have := (sq_le_sq₀ (abs_nonneg (y i)) (div_nonneg hq hd0.le)).mpr (h i)
        simpa only [sq_abs] using this)
      _ = _ := by simp
  have hdiv : (d : ℝ) * (q / d) ^ 2 ≤ q ^ 2 := by
    have he : (d : ℝ) * (q / d) ^ 2 = q ^ 2 / d := by field_simp
    rw [he]
    exact (div_le_iff₀ hd0).mpr (by nlinarith [sq_nonneg q])
  nlinarith [norm_nonneg y]

theorem StandardBrownianMotion.integer_increment_tail {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P)
    (a : ℝ≥0) {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : 0 < q) :
    P {ω | ∃ s : ℕ, s ≤ m ∧ q < ‖B (a + s) ω - B a ω‖} ≤
      ENNReal.ofReal (2 * (d : ℝ) * (m + 1 : ℕ) *
        Real.exp (-((q / d) ^ 2 / (2 * m)))) := by
  let := hB.gaussian.isProbabilityMeasure
  have hfamily := (brownian_family_of_euclidean hB.gaussian hB.mean
    hB.covariance hB.continuous_paths).shift a
  let E := fun (s : ℕ) (i : Fin d) => {ω | q / d < |B (a + s) ω i - B a ω i|}
  have hcoord (s : ℕ) (hs : s ≤ m) (i : Fin d) :
      P.real (E s i) ≤ 2 * Real.exp (-((q / d) ^ 2 / (2 * m))) := by
    have hL := (hfamily.coordinate i).toIsPreBrownianReal.hasLaw_eval (s : ℝ≥0)
    have hg : HasSubgaussianMGF (fun ω => B (a + s) ω i - B a ω i) (m : ℝ≥0) P := by
      have hmapG : HasSubgaussianMGF id (s : ℝ≥0)
          (P.map (fun ω => B (a + s) ω i - B a ω i)) := by
        rw [hL.map_eq]
        exact gaussianReal_subgaussian _
      have hsG := hmapG.of_map hL.aemeasurable
      constructor
      · exact hsG.integrable_exp_mul
      · intro t
        exact (hsG.mgf_le t).trans (Real.exp_le_exp.mpr (by
          have hsm : (s : ℝ) ≤ m := by exact_mod_cast hs
          simpa only [NNReal.coe_natCast] using
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsm (sq_nonneg t)) (by norm_num : (0 : ℝ) ≤ 2))))
    exact subgaussian_abs_tail hg (by positivity)
  have hsub : {ω | ∃ s : ℕ, s ≤ m ∧ q < ‖B (a + s) ω - B a ω‖} ⊆
      ⋃ s ∈ Finset.range (m + 1), ⋃ i ∈ (Finset.univ : Finset (Fin d)), E s i := by
    rintro ω ⟨s, hs, he⟩
    obtain ⟨i, hi⟩ := exists_large_coordinate hd hq.le he
    exact mem_iUnion₂.mpr ⟨s, Finset.mem_range.mpr (by omega),
      mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩⟩
  have hreal : P.real {ω | ∃ s : ℕ, s ≤ m ∧ q < ‖B (a + s) ω - B a ω‖} ≤
      2 * (d : ℝ) * (m + 1 : ℕ) * Real.exp (-((q / d) ^ 2 / (2 * m))) := by
    apply (measureReal_mono (h₂ := measure_ne_top P _) hsub).trans
    apply (measureReal_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ s ∈ Finset.range (m + 1), ∑ i : Fin d,
          2 * Real.exp (-((q / d) ^ 2 / (2 * m))) := by
        apply Finset.sum_le_sum
        intro s hs
        exact (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum (fun i _ => hcoord s (by have := Finset.mem_range.mp hs; omega) i))
      _ = _ := by simp; ring
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    (by rwa [ENNReal.toReal_ofReal (by positivity)])

end Capacity
