import Capacity.PoissonFirstJumpIsotropy
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-! A dimension-free projection MGF bound for rotationally invariant laws
supported in the ball of radius sqrt(d). Averaging over the 2^d diagonal
directions avoids assuming a spherical concentration theorem. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Classical

namespace Capacity

def diagonalDirection (d : ℕ) (s : Fin d → Bool) : Space d :=
  WithLp.toLp 2 (fun i => (if s i then 1 else -1) / Real.sqrt d)

theorem diagonalDirection_norm {d : ℕ} (hd : 0 < d) (s : Fin d → Bool) :
    ‖diagonalDirection d s‖ = 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : ‖diagonalDirection d s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have he (i : Fin d) : diagonalDirection d s i ^ 2 = 1 / (d : ℝ) := by
      simp only [diagonalDirection, PiLp.toLp_apply, div_pow]
      rw [Real.sq_sqrt hdR.le]
      split <;> norm_num
    simp_rw [he]
    simp [hdR.ne']
  nlinarith [norm_nonneg (diagonalDirection d s)]

theorem sign_exponential_sum_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ℝ) :
    (∑ s : ι → Bool, Real.exp (∑ i, if s i then t i else -t i)) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp ((∑ i, t i ^ 2) / 2) := by
  have he : (∑ s : ι → Bool, Real.exp (∑ i, if s i then t i else -t i)) =
      ∏ i, (Real.exp (t i) + Real.exp (-t i)) := by
    simp_rw [Real.exp_sum]
    rw [← Fintype.prod_sum (fun i (s : Bool) => Real.exp (if s then t i else -t i))]
    congr 1
    funext i
    simp
  rw [he]
  calc
    _ ≤ ∏ i, 2 * Real.exp (t i ^ 2 / 2) := by
      apply Finset.prod_le_prod (fun i _ => by positivity)
      intro i _
      have h := Real.cosh_le_exp_half_sq (t i)
      rw [Real.cosh_eq] at h
      linarith
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      simp [Finset.sum_div]

theorem diagonal_exponential_sum_bound {d : ℕ} (hd : 0 < d)
    (y : Space d) (t : ℝ) :
    (∑ s : Fin d → Bool, Real.exp (t * ⟪diagonalDirection d s, y⟫)) ≤
      (2 : ℝ) ^ d * Real.exp (t ^ 2 * ‖y‖ ^ 2 / (2 * d)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hform (s : Fin d → Bool) : t * ⟪diagonalDirection d s, y⟫ =
      ∑ i : Fin d, if s i then t * y i / Real.sqrt d else -(t * y i / Real.sqrt d) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, diagonalDirection,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring
  simp_rw [hform]
  have h := sign_exponential_sum_bound (fun i : Fin d => t * y i / Real.sqrt d)
  have hsum : (∑ i : Fin d, (t * y i / Real.sqrt d) ^ 2) =
      t ^ 2 * ‖y‖ ^ 2 / d := by
    simp_rw [div_pow, mul_pow, Real.sq_sqrt hdR.le]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  rw [hsum, Fintype.card_fin] at h
  simpa only [div_div, mul_comm (d : ℝ) 2] using h

theorem rotational_integral_exp_eq {d : ℕ} (ν : Measure (Space d))
    (hrot : ∀ T : Space d ≃ₗᵢ[ℝ] Space d, ν.map T = ν)
    {a b : Space d} (hab : ‖a‖ = ‖b‖) (t : ℝ) :
    (∫ y, Real.exp (t * ⟪a, y⟫) ∂ν) = ∫ y, Real.exp (t * ⟪b, y⟫) ∂ν := by
  let T := (ℝ ∙ (a - b))ᗮ.reflection
  have hT : T a = b := Submodule.reflection_sub hab
  calc
    _ = ∫ y, Real.exp (t * ⟪b, T y⟫) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        change Real.exp (t * ⟪a, y⟫) = Real.exp (t * ⟪b, T y⟫)
        rw [← hT, T.inner_map_map])
    _ = ∫ y, Real.exp (t * ⟪b, y⟫) ∂ν.map T :=
      (integral_map T.continuous.measurable.aemeasurable
        (show Measurable (fun y : Space d => Real.exp (t * ⟪b, y⟫)) by fun_prop).aestronglyMeasurable).symm
    _ = _ := by rw [hrot]

/-- Each unit projection is subgaussian with parameter one. Rotation
invariance and the support condition suffice; no independence of the
coordinates of y is assumed. -/
theorem rotational_bounded_projection_subgaussian {d : ℕ} (hd : 0 < d)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (hrot : ∀ T : Space d ≃ₗᵢ[ℝ] Space d, ν.map T = ν)
    (hbound : ∀ᵐ y ∂ν, ‖y‖ ^ 2 ≤ d) {e : Space d} (he : ‖e‖ = 1) :
    HasSubgaussianMGF (fun y => ⟪e, y⟫) 1 ν := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hint (u : Space d) (hu : ‖u‖ = 1) (t : ℝ) :
      Integrable (fun y => Real.exp (t * ⟪u, y⟫)) ν := by
    apply (integrable_const (Real.exp (|t| * Real.sqrt d))).mono' (by fun_prop)
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hyn : ‖y‖ ≤ Real.sqrt d := (Real.le_sqrt (norm_nonneg _) hdR.le).mpr hy
    have hi := abs_real_inner_le_norm u y
    rw [hu, one_mul] at hi
    calc
      t * ⟪u, y⟫ ≤ |t * ⟪u, y⟫| := le_abs_self _
      _ = |t| * |⟪u, y⟫| := abs_mul _ _
      _ ≤ |t| * Real.sqrt d := mul_le_mul_of_nonneg_left (hi.trans hyn) (abs_nonneg _)
  refine ⟨hint e he, ?_⟩
  intro t
  have hp : (0 : ℝ) < 2 ^ d := by positivity
  have hsum : (2 : ℝ) ^ d * (∫ y, Real.exp (t * ⟪e, y⟫) ∂ν) =
      ∫ y, ∑ s : Fin d → Bool, Real.exp (t * ⟪diagonalDirection d s, y⟫) ∂ν := by
    rw [integral_finsetSum _ (fun s _ => hint _ (diagonalDirection_norm hd s) t)]
    have heq (s : Fin d → Bool) :
        (∫ y, Real.exp (t * ⟪diagonalDirection d s, y⟫) ∂ν) =
          ∫ y, Real.exp (t * ⟪e, y⟫) ∂ν :=
      rotational_integral_exp_eq ν hrot ((diagonalDirection_norm hd s).trans he.symm) t
    simp [heq]
  have hle : (∫ y, ∑ s : Fin d → Bool,
      Real.exp (t * ⟪diagonalDirection d s, y⟫) ∂ν) ≤
      (2 : ℝ) ^ d * Real.exp (t ^ 2 / 2) := by
    calc
      _ ≤ ∫ _y : Space d, (2 : ℝ) ^ d * Real.exp (t ^ 2 / 2) ∂ν := by
        apply integral_mono_ae
          (integrable_finsetSum _ (fun s _ => hint _ (diagonalDirection_norm hd s) t))
          (integrable_const _)
        filter_upwards [hbound] with y hy
        apply (diagonal_exponential_sum_bound hd y t).trans
        apply mul_le_mul_of_nonneg_left _ hp.le
        apply Real.exp_le_exp.mpr
        apply (div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mpr
        nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
      _ = _ := by simp
  rw [← hsum] at hle
  simpa [mgf] using (mul_le_mul_iff_right₀ hp).mp hle

end Capacity
