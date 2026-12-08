import Capacity.IndependentSumMoments
import Capacity.CyclicPartialSums

/-! The numerical 1/536 endpoint bound for the initial reference block.
The reverse second-moment bound is proved using a pointwise square and
integration, then specialized to the original Poisson increments. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped RealInnerProductSpace ENNReal

namespace Capacity

theorem square_tail_lower_of_fourth_moment {Ω : Type*} [MeasurableSpace Ω]
    (κ : Measure Ω) [IsProbabilityMeasure κ] {X : Ω → ℝ} (hX : Measurable X)
    (h2 : Integrable (fun x => X x ^ 2) κ) (h4 : Integrable (fun x => X x ^ 4) κ)
    {a : ℝ} (ha : 0 < a) (hm2 : ∫ x, X x ^ 2 ∂κ = a)
    (hm4 : ∫ x, X x ^ 4 ∂κ ≤ 67 * a ^ 2) :
    (1 / 268 : ℝ) ≤ κ.real {x | a / 2 ≤ X x ^ 2} := by
  let E := {x | a / 2 ≤ X x ^ 2}
  have hE : MeasurableSet E := measurableSet_le measurable_const (hX.pow_const 2)
  have hI : Integrable (E.indicator (fun _ : Ω => 67 * a ^ 2)) κ :=
    (integrable_const _).indicator hE
  have hfirst : Integrable (fun x => a ^ 2 / 2 + E.indicator (fun _ : Ω => 67 * a ^ 2) x) κ :=
    (integrable_const _).add hI
  have hright : Integrable (fun x => a ^ 2 / 2 +
      E.indicator (fun _ : Ω => 67 * a ^ 2) x + (1 / 268 : ℝ) * X x ^ 4) κ :=
    hfirst.add (h4.const_mul _)
  have hpoint (x : Ω) : a * X x ^ 2 ≤ a ^ 2 / 2 +
      E.indicator (fun _ : Ω => 67 * a ^ 2) x + (1 / 268 : ℝ) * X x ^ 4 := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      nlinarith [sq_nonneg (X x ^ 2 - 134 * a), sq_nonneg a]
    · rw [indicator_of_notMem hx]
      have hsmall : X x ^ 2 < a / 2 := lt_of_not_ge hx
      have hmul := mul_le_mul_of_nonneg_left hsmall.le ha.le
      nlinarith [sq_nonneg (X x ^ 2)]
  have hint := integral_mono (h2.const_mul a) hright hpoint
  rw [integral_const_mul, hm2, integral_add hfirst (h4.const_mul _),
    integral_add (integrable_const _) hI, integral_const,
    probReal_univ, one_smul, integral_indicator_const _ hE,
    smul_eq_mul, integral_const_mul] at hint
  have hprod : a ^ 2 * ((1 / 268 : ℝ) - κ.real E) ≤ 0 := by nlinarith
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod (sq_pos_of_pos ha))

/-- The endpoint lower bound required by the initial-block cyclic argument.
The only stochastic hypothesis is the original Poisson count specification. -/
theorem UnitPoissonCountLaw.iidSum_directional_endpoint_lower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / 536 : ℝ) ≤
      iidSumLaw (poissonFirstJumpLaw μ config) n
        {y | Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2) ≤ ⟪e, y⟫} := by
  have := hProcess.firstJumpLaw_probability
  have := iidSumLaw_probability (poissonFirstJumpLaw μ config) n
  let κ := iidSumLaw (poissonFirstJumpLaw μ config) n
  let a := (n : ℝ) * poissonDirectionalMoment μ config e 2
  let b := Real.sqrt (a / 2)
  have ha : 0 < a := mul_pos (by exact_mod_cast hn)
    (hProcess.firstJump_directional_second_pos (by omega) he)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb2 : b ^ 2 = a / 2 := Real.sq_sqrt (by positivity)
  have hi := integrable_iidSum_inner_pow (poissonFirstJumpLaw μ config) e
    (Q := 4) (fun q hq => hProcess.integrable_firstJump_inner_pow (by omega) (hq.trans hd) e) n
  have hm := hProcess.iidSum_directional_moments hd he n
  have hm4 : (∫ y, ⟪e, y⟫ ^ 4 ∂κ) ≤ 67 * a ^ 2 := by
    simpa only [a, mul_pow, mul_assoc] using hm.2
  have htail := square_tail_lower_of_fourth_moment κ (by fun_prop) (hi 2 (by norm_num))
    (hi 4 le_rfl) ha hm.1 hm4
  let P := {y : Space d | b ≤ ⟪e, y⟫}
  let Q := {y : Space d | ⟪e, y⟫ ≤ -b}
  have hP : MeasurableSet P := measurableSet_le measurable_const (by fun_prop)
  have hneg : κ Q = κ P := by
    have hmap := hProcess.iidSum_isometry (by omega) (LinearIsometryEquiv.neg ℝ) n
    have heq := congrArg (fun θ : Measure (Space d) => θ P) hmap
    rw [Measure.map_apply (by fun_prop) hP] at heq
    have hpre : (LinearIsometryEquiv.neg ℝ : Space d → Space d) ⁻¹' P = Q := by
      ext y
      simp only [P, Q, mem_preimage, mem_ofPred_eq, LinearIsometryEquiv.coe_neg, inner_neg_right]
      constructor <;> intro h <;> linarith
    rw [hpre] at heq
    exact heq
  have hsplit : {y : Space d | a / 2 ≤ ⟪e, y⟫ ^ 2} = P ∪ Q := by
    ext y
    change a / 2 ≤ ⟪e, y⟫ ^ 2 ↔ b ≤ ⟪e, y⟫ ∨ ⟪e, y⟫ ≤ -b
    constructor
    · intro h
      by_cases hpos : b ≤ ⟪e, y⟫
      · exact Or.inl hpos
      · right; nlinarith
    · rintro (h | h) <;> nlinarith
  rw [hsplit] at htail
  have hsame : κ.real Q = κ.real P := congrArg ENNReal.toReal hneg
  have hu := measureReal_union_le (μ := κ) P Q
  rw [hsame] at hu
  have hp : (1 / 536 : ℝ) ≤ κ.real P := by linarith
  exact ENNReal.ofReal_le_of_le_toReal hp

/-- The 1/536 estimate transferred to the exact reference path law used
in the finite Poisson comparison. -/
theorem UnitPoissonCountLaw.reference_endpoint_lower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / 536 : ℝ) ≤
      iidReferencePathLaw (poissonFirstJumpLaw μ config) 0 n
        {v | Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2) ≤ ⟪e, v n⟫} := by
  have := hProcess.firstJumpLaw_probability
  let b := Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2)
  have hE : MeasurableSet {y : Space d | b ≤ ⟪e, y⟫} :=
    measurableSet_le measurable_const (by fun_prop)
  have hlaw := congrArg (fun θ : Measure (Space d) => θ {y | b ≤ ⟪e, y⟫})
    (iidReferencePathLaw_centered_endpoint (poissonFirstJumpLaw μ config) 0 n)
  rw [Measure.map_apply (by fun_prop) hE] at hlaw
  simp only [sub_zero, preimage_ofPred_eq] at hlaw
  rw [hlaw]
  exact hProcess.iidSum_directional_endpoint_lower hd he hn

/-- Quantitative inward partial sums for the original reference increments.
This discharges the endpoint probability appearing in the earlier cyclic
bound. It does not yet impose the separate first-jump or radius conditions. -/
theorem UnitPoissonCountLaw.reference_inward_numerical_lower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / 536 : ℝ) / n ≤
      iidReferencePathLaw (poissonFirstJumpLaw μ config) 0 n
        (inwardPartialSumEvent (innerSL ℝ e)
          n (Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2))) := by
  have := hProcess.firstJumpLaw_probability
  have h := hProcess.reference_inward_lower (innerSL ℝ e) hn
    (Real.sqrt_nonneg ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2))
  apply le_trans _ h
  exact ENNReal.div_le_div_right (hProcess.reference_endpoint_lower hd he hn) _

end Capacity
