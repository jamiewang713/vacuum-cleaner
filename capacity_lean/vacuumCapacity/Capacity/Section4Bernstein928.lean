import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic

/-! A bounded-variable Bernstein estimate for the independent blocks in Once §4.2.

The exponential-moment bound uses the actual second moment, so it remains useful
when the deterministic truncation bound is much larger than the standard deviation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace Capacity.Draft928

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Bounded scalar variables have an integrable exponential at every real parameter. -/
theorem integrable_exp_mul_of_abs_le [IsFiniteMeasure μ]
    {X : Ω → ℝ} {b θ : ℝ} (hX : Measurable X)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ b) :
    Integrable (fun ω => Real.exp (θ * X ω)) μ := by
  apply Integrable.of_bound (by fun_prop) (Real.exp (|θ| * b))
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    θ * X ω ≤ |θ * X ω| := le_abs_self _
    _ = |θ| * |X ω| := abs_mul _ _
    _ ≤ |θ| * b := mul_le_mul_of_nonneg_left hω (abs_nonneg _)

/-- A centered bounded variable has a quadratic mgf estimate for small parameters.
The coefficient is its second moment, not the square of its deterministic bound. -/
theorem mgf_le_exp_secondMoment_of_abs_le [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {b θ : ℝ} (hX : Measurable X)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ b)
    (hmean : (∫ ω, X ω ∂μ) = 0) (hθ : |θ| * b ≤ 1) :
    mgf X μ θ ≤ Real.exp (θ ^ 2 * ∫ ω, X ω ^ 2 ∂μ) := by
  have hInt : Integrable X μ :=
    Integrable.of_bound hX.aestronglyMeasurable b (by simpa only [Real.norm_eq_abs] using hb)
  have hInt2 : Integrable (fun ω => X ω ^ 2) μ := by
    apply Integrable.of_bound (by fun_prop) (b ^ 2)
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (X ω)) ((abs_nonneg _).trans hω)).mpr hω
  have hpoint : ∀ᵐ ω ∂μ,
      Real.exp (θ * X ω) ≤ 1 + θ * X ω + θ ^ 2 * X ω ^ 2 := by
    filter_upwards [hb] with ω hω
    have hsmall : ‖θ * X ω‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans hθ
    have hTaylor := Real.norm_exp_sub_one_sub_id_le hsmall
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at hTaylor
    have hu := (le_abs_self (Real.exp (θ * X ω) - 1 - θ * X ω)).trans hTaylor
    nlinarith
  calc
    mgf X μ θ ≤ ∫ ω, 1 + θ * X ω + θ ^ 2 * X ω ^ 2 ∂μ :=
      integral_mono_ae (integrable_exp_mul_of_abs_le hX hb)
        (((integrable_const 1).add (hInt.const_mul θ)).add (hInt2.const_mul (θ ^ 2))) hpoint
    _ = 1 + θ ^ 2 * ∫ ω, X ω ^ 2 ∂μ := by
      have hlin : Integrable (fun ω : Ω => 1 + θ * X ω) μ :=
        (integrable_const 1).add (hInt.const_mul θ)
      rw [integral_add hlin
        (hInt2.const_mul (θ ^ 2)), integral_add (integrable_const 1) (hInt.const_mul θ)]
      simp [integral_const_mul, hmean]
    _ ≤ Real.exp (θ ^ 2 * ∫ ω, X ω ^ 2 ∂μ) := by
      simpa [add_comm] using Real.add_one_le_exp (θ ^ 2 * ∫ ω, X ω ^ 2 ∂μ)

/-- Independence adds the second-moment costs in the small-parameter mgf bound. -/
theorem mgf_sum_le_exp_secondMoments [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (s : Finset ι) {b θ : ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hmean : ∀ i ∈ s, (∫ ω, X i ω ∂μ) = 0)
    (hθ : |θ| * b ≤ 1) :
    mgf (∑ i ∈ s, X i) μ θ ≤
      Real.exp (θ ^ 2 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) := by
  classical
  rw [hind.mgf_sum hX s, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => mgf_nonneg)
    (fun i hi => mgf_le_exp_secondMoment_of_abs_le (hX i) (hb i hi) (hmean i hi) hθ)

/-- Chernoff's inequality with the Bernstein small-parameter mgf estimate. -/
theorem measure_sum_ge_le_exp_secondMoments [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (s : Finset ι) {b θ x : ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hmean : ∀ i ∈ s, (∫ ω, X i ω ∂μ) = 0)
    (hθ0 : 0 ≤ θ) (hθ : θ * b ≤ 1) :
    μ.real {ω | x ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-θ * x + θ ^ 2 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) := by
  have hInt := hind.integrable_exp_mul_sum hX
    (fun i hi => integrable_exp_mul_of_abs_le (θ := θ) (hX i) (hb i hi))
  have hMarkov := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ s, X i) x hθ0 hInt
  simp only [Finset.sum_apply] at hMarkov
  refine hMarkov.trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (mgf_sum_le_exp_secondMoments s hX hind hb hmean (by simpa [abs_of_nonneg hθ0] using hθ))
    (Real.exp_pos _).le

/-- A Bernstein upper-tail estimate with absolute constants. The sum of the
second moments may be bounded by any nonnegative `V`. -/
theorem measure_sum_ge_le_bernstein [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (s : Finset ι) {b V x : ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hmean : ∀ i ∈ s, (∫ ω, X i ω ∂μ) = 0)
    (hb0 : 0 < b) (hV : 0 ≤ V) (hx : 0 < x)
    (hvariance : (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) ≤ V) :
    μ.real {ω | x ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-x ^ 2 / (4 * (V + b * x))) := by
  let D := V + b * x
  have hD : 0 < D := add_pos_of_nonneg_of_pos hV (mul_pos hb0 hx)
  let θ := x / (2 * D)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθb : θ * b ≤ 1 := by
    change x / (2 * D) * b ≤ 1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * D)]
    dsimp [D]
    nlinarith [mul_pos hb0 hx]
  have hθV : θ * V ≤ x / 2 := by
    change x / (2 * D) * V ≤ x / 2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * D)]
    have hVD : V ≤ D := le_add_of_nonneg_right (mul_pos hb0 hx).le
    nlinarith [mul_le_mul_of_nonneg_left hVD hx.le]
  have hcost : θ ^ 2 * V ≤ θ * x / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hθV hθ0]
  refine (measure_sum_ge_le_exp_secondMoments s hX hind hb hmean hθ0 hθb).trans ?_
  apply Real.exp_le_exp.mpr
  calc
    -θ * x + θ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)
        ≤ -θ * x + θ ^ 2 * V := by gcongr
    _ ≤ -θ * x / 2 := by linarith
    _ = -x ^ 2 / (4 * (V + b * x)) := by
      change -(x / (2 * D)) * x / 2 = -x ^ 2 / (4 * D)
      field_simp
      ring

/-- Two-sided Bernstein estimate for independent centered bounded variables. -/
theorem measure_abs_sum_ge_le_bernstein [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (s : Finset ι) {b V x : ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hmean : ∀ i ∈ s, (∫ ω, X i ω ∂μ) = 0)
    (hb0 : 0 < b) (hV : 0 ≤ V) (hx : 0 < x)
    (hvariance : (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) ≤ V) :
    μ.real {ω | x ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-x ^ 2 / (4 * (V + b * x))) := by
  have hpos := measure_sum_ge_le_bernstein s hX hind hb hmean hb0 hV hx hvariance
  have hindNeg : iIndepFun (fun i ω => -X i ω) μ :=
    hind.comp (fun _ => Neg.neg) (fun _ => measurable_neg)
  have hneg := measure_sum_ge_le_bernstein (X := fun i ω => -X i ω)
    s (fun i => (hX i).neg) hindNeg
    (fun i hi => by simpa only [abs_neg] using hb i hi)
    (fun i hi => by simp only [integral_neg, hmean i hi, neg_zero])
    hb0 hV hx (by simpa only [neg_sq] using hvariance)
  have hset : {ω | x ≤ |∑ i ∈ s, X i ω|} =
      {ω | x ≤ ∑ i ∈ s, X i ω} ∪ {ω | x ≤ ∑ i ∈ s, -X i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs, Finset.sum_neg_distrib]
  rw [hset]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- A union bound gives the maximal estimate needed for the independent block
endpoints. No independence between the different prefix events is needed. -/
theorem measure_max_abs_partialSum_ge_le_bernstein [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (K : ℕ) {b V x : ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hb : ∀ i < K, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hmean : ∀ i < K, (∫ ω, X i ω ∂μ) = 0)
    (hb0 : 0 < b) (hV : 0 ≤ V) (hx : 0 < x)
    (hvariance : (∑ i ∈ Finset.range K, ∫ ω, X i ω ^ 2 ∂μ) ≤ V) :
    μ.real {ω | ∃ k ≤ K, x ≤ |∑ i ∈ Finset.range k, X i ω|} ≤
      2 * (K + 1 : ℕ) * Real.exp (-x ^ 2 / (4 * (V + b * x))) := by
  have hprefix (k : ℕ) (hk : k ≤ K) :
      μ.real {ω | x ≤ |∑ i ∈ Finset.range k, X i ω|} ≤
        2 * Real.exp (-x ^ 2 / (4 * (V + b * x))) := by
    apply measure_abs_sum_ge_le_bernstein (Finset.range k) hX hind
      (fun i hi => hb i ((Finset.mem_range.mp hi).trans_le hk))
      (fun i hi => hmean i ((Finset.mem_range.mp hi).trans_le hk)) hb0 hV hx
    refine le_trans ?_ hvariance
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun i _ _ => integral_nonneg fun ω => sq_nonneg (X i ω))
  have hset : {ω | ∃ k ≤ K, x ≤ |∑ i ∈ Finset.range k, X i ω|} =
      ⋃ k ∈ Finset.range (K + 1), {ω | x ≤ |∑ i ∈ Finset.range k, X i ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    (∑ k ∈ Finset.range (K + 1),
        μ.real {ω | x ≤ |∑ i ∈ Finset.range k, X i ω|})
        ≤ ∑ _k ∈ Finset.range (K + 1),
          2 * Real.exp (-x ^ 2 / (4 * (V + b * x))) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hprefix k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = 2 * (K + 1 : ℕ) * Real.exp (-x ^ 2 / (4 * (V + b * x))) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end Capacity.Draft928
