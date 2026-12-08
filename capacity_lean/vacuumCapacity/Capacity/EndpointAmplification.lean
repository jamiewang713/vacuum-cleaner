import Capacity.GaussianBallRadius
import Capacity.SymmetricEndpointTail

/-! Fixed-block amplification of the original Poisson endpoint estimate.
This avoids invoking a central limit theorem as an additional assumption. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Capacity

theorem iidSumLaw_add {d : ℕ} (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (m n : ℕ) : iidSumLaw ν (m + n) = iidSumLaw ν m ∗ iidSumLaw ν n := by
  have := iidSumLaw_probability ν n
  induction m with
  | zero => simp [iidSumLaw]
  | succ m ih =>
      have := iidSumLaw_probability ν m
      rw [Nat.succ_add, iidSumLaw, ih, iidSumLaw, Measure.conv_assoc]

theorem convolution_halfspace_lower {d : ℕ} (ν κ : Measure (Space d))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] (e : Space d) (a b : ℝ) :
    ν {y | a ≤ ⟪e, y⟫} * κ {y | b ≤ ⟪e, y⟫} ≤
      (ν ∗ κ) {y | a + b ≤ ⟪e, y⟫} := by
  rw [← Measure.prod_prod, Measure.conv,
    Measure.map_apply (by fun_prop) (measurableSet_le measurable_const (by fun_prop))]
  apply measure_mono
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change a + b ≤ ⟪e, x + y⟫
  rw [inner_add_right]
  exact add_le_add hx hy

theorem UnitPoissonCountLaw.iidSum_nonnegative_projection
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (e : Space d) (n : ℕ) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤
      iidSumLaw (poissonFirstJumpLaw μ config) n {y | 0 ≤ ⟪e, y⟫} := by
  have := hProcess.firstJumpLaw_probability
  have := iidSumLaw_probability (poissonFirstJumpLaw μ config) n
  let κ := iidSumLaw (poissonFirstJumpLaw μ config) n
  let P := {y : Space d | 0 ≤ ⟪e, y⟫}
  let Q := {y : Space d | ⟪e, y⟫ ≤ 0}
  have hP : MeasurableSet P := measurableSet_le measurable_const (by fun_prop)
  have hneg : κ Q = κ P := by
    have h := congrArg (fun θ : Measure (Space d) => θ P)
      (hProcess.iidSum_isometry hd (LinearIsometryEquiv.neg ℝ) n)
    rw [Measure.map_apply (by fun_prop) hP] at h
    simpa only [P, Q, preimage_ofPred_eq, LinearIsometryEquiv.coe_neg,
      inner_neg_right, neg_nonneg] using h
  have hcover : P ∪ Q = univ := by ext y; exact iff_true_intro (le_total 0 ⟪e, y⟫)
  have h := measureReal_union_le (μ := κ) P Q
  rw [hcover, probReal_univ] at h
  have heq : κ.real Q = κ.real P := congrArg ENNReal.toReal hneg
  rw [heq] at h
  exact ENNReal.ofReal_le_of_le_toReal (by linarith : (1 / 2 : ℝ) ≤ κ.real P)

theorem iidSum_block_endpoint_lower {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (e : Space d) {q : ℕ} {b : ℝ} {p : ℝ≥0∞}
    (hp : p ≤ iidSumLaw ν q {y | b ≤ ⟪e, y⟫}) (L : ℕ) :
    p ^ L ≤ iidSumLaw ν (L * q) {y | (L : ℝ) * b ≤ ⟪e, y⟫} := by
  induction L with
  | zero => simp [iidSumLaw]
  | succ L ih =>
      have := iidSumLaw_probability ν (L * q)
      have := iidSumLaw_probability ν q
      have h := (mul_le_mul' ih hp).trans
        (convolution_halfspace_lower (iidSumLaw ν (L * q)) (iidSumLaw ν q) e (L * b) b)
      simpa only [pow_succ, Nat.succ_mul, iidSumLaw_add, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul] using h

/-- Each additional block raises the displacement threshold by an absolute
multiple of sqrt(q), while paying a dimension-independent probability. -/
theorem UnitPoissonCountLaw.iidSum_amplified_endpoint_lower
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 4 ≤ d) {e : Space d} (he : ‖e‖ = 1) {q : ℕ} (hq : 0 < q)
    (L m : ℕ) :
    ENNReal.ofReal (1 / 536 : ℝ) ^ L * ENNReal.ofReal (1 / 2 : ℝ) ≤
      iidSumLaw (poissonFirstJumpLaw μ config) (L * q + m)
        {y | (L : ℝ) * Real.sqrt ((q : ℝ) * (Real.exp (-1) * Real.log 2 / 16) / 2)
          ≤ ⟪e, y⟫} := by
  have := hProcess.firstJumpLaw_probability
  let ν := poissonFirstJumpLaw μ config
  have := iidSumLaw_probability ν (L * q)
  have := iidSumLaw_probability ν m
  let b := Real.sqrt ((q : ℝ) * (Real.exp (-1) * Real.log 2 / 16) / 2)
  have hb : b ≤ Real.sqrt ((q : ℝ) * poissonDirectionalMoment μ config e 2 / 2) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hProcess.directional_variance_uniform_lower (by omega) he) (by positivity)) (by norm_num)
  have hp : ENNReal.ofReal (1 / 536 : ℝ) ≤ iidSumLaw ν q {y | b ≤ ⟪e, y⟫} :=
    (hProcess.iidSum_directional_endpoint_lower hd he hq).trans
      (measure_mono (fun _ hy => hb.trans hy))
  have h := (mul_le_mul' (iidSum_block_endpoint_lower ν e hp L)
    (hProcess.iidSum_nonnegative_projection (by omega) e m)).trans
      (convolution_halfspace_lower (iidSumLaw ν (L * q)) (iidSumLaw ν m) e (L * b) 0)
  simpa only [iidSumLaw_add, add_zero] using h

end Capacity
