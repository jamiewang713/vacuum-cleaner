import Capacity.PoissonDirectionalMoments
import Capacity.ReferencePathConcentration
import Mathlib.MeasureTheory.Integral.Prod

/-! Second and fourth moments of the actual independent reference sums.
The generic convolution identities are specialized to the Poisson first
jump, discharging their integrability and centering premises. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped RealInnerProductSpace

namespace Capacity

theorem integrable_conv_inner_pow {d q : ℕ} (ν κ : Measure (Space d))
    [SFinite ν] [SFinite κ] (e : Space d)
    (hν : ∀ j ≤ q, Integrable (fun y => ⟪e, y⟫ ^ j) ν)
    (hκ : ∀ j ≤ q, Integrable (fun y => ⟪e, y⟫ ^ j) κ) :
    Integrable (fun y => ⟪e, y⟫ ^ q) (ν ∗ κ) := by
  rw [Measure.conv]
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  change Integrable (fun p : Space d × Space d => ⟪e, p.1 + p.2⟫ ^ q) (ν.prod κ)
  simp_rw [inner_add_right, add_pow]
  apply integrable_finsetSum
  intro j hj
  exact ((hν j (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))).mul_prod
    (hκ (q - j) (Nat.sub_le _ _))).mul_const _

theorem integral_conv_inner_pow {d q : ℕ} (ν κ : Measure (Space d))
    [SFinite ν] [SFinite κ] (e : Space d)
    (hν : ∀ j ≤ q, Integrable (fun y => ⟪e, y⟫ ^ j) ν)
    (hκ : ∀ j ≤ q, Integrable (fun y => ⟪e, y⟫ ^ j) κ) :
    (∫ y, ⟪e, y⟫ ^ q ∂(ν ∗ κ)) =
      ∑ j ∈ Finset.range (q + 1),
        (∫ y, ⟪e, y⟫ ^ j ∂ν) * (∫ y, ⟪e, y⟫ ^ (q - j) ∂κ) * (q.choose j : ℝ) := by
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_add_right, add_pow]
  rw [integral_finsetSum _ (fun j hj =>
    ((hν j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).mul_prod
      (hκ (q - j) (Nat.sub_le _ _))).mul_const _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const, integral_prod_mul (fun y : Space d => ⟪e, y⟫ ^ j)
    (fun y : Space d => ⟪e, y⟫ ^ (q - j))]

theorem integrable_iidSum_inner_pow {d Q : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (e : Space d)
    (hν : ∀ q ≤ Q, Integrable (fun y => ⟪e, y⟫ ^ q) ν) (n : ℕ) :
    ∀ q ≤ Q, Integrable (fun y => ⟪e, y⟫ ^ q) (iidSumLaw ν n) := by
  induction n with
  | zero => intro q _; exact integrable_dirac (by finiteness)
  | succ n ih =>
      have := iidSumLaw_probability ν n
      intro q hq
      exact integrable_conv_inner_pow ν (iidSumLaw ν n) e
        (fun j hj => hν j (hj.trans hq)) (fun j hj => ih j (hj.trans hq))

theorem iidSum_inner_second {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (e : Space d)
    (hν : ∀ q ≤ 2, Integrable (fun y => ⟪e, y⟫ ^ q) ν)
    (hmean : ∫ y, ⟪e, y⟫ ∂ν = 0) (n : ℕ) :
    (∫ y, ⟪e, y⟫ ^ 2 ∂iidSumLaw ν n) = (n : ℝ) * ∫ y, ⟪e, y⟫ ^ 2 ∂ν := by
  induction n with
  | zero => simp [iidSumLaw]
  | succ n ih =>
      have := iidSumLaw_probability ν n
      have h := integral_conv_inner_pow ν (iidSumLaw ν n) e hν
        (integrable_iidSum_inner_pow ν e hν n)
      change (∫ y, ⟪e, y⟫ ^ 2 ∂(ν ∗ iidSumLaw ν n)) = _
      rw [h]
      norm_num [Finset.sum_range_succ, hmean, ih]
      ring

theorem iidSum_inner_fourth {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (e : Space d)
    (hν : ∀ q ≤ 4, Integrable (fun y => ⟪e, y⟫ ^ q) ν)
    (hmean : ∫ y, ⟪e, y⟫ ∂ν = 0) (hthird : ∫ y, ⟪e, y⟫ ^ 3 ∂ν = 0) (n : ℕ) :
    (∫ y, ⟪e, y⟫ ^ 4 ∂iidSumLaw ν n) =
      (n : ℝ) * (∫ y, ⟪e, y⟫ ^ 4 ∂ν) +
        3 * (n : ℝ) * ((n : ℝ) - 1) * (∫ y, ⟪e, y⟫ ^ 2 ∂ν) ^ 2 := by
  induction n with
  | zero => simp [iidSumLaw]
  | succ n ih =>
      have := iidSumLaw_probability ν n
      have h := integral_conv_inner_pow ν (iidSumLaw ν n) e hν
        (integrable_iidSum_inner_pow ν e hν n)
      change (∫ y, ⟪e, y⟫ ^ 4 ∂(ν ∗ iidSumLaw ν n)) = _
      rw [h]
      have hs := iidSum_inner_second ν e (fun q hq => hν q (by omega)) hmean n
      norm_num [Finset.sum_range_succ, Nat.choose, hmean, hthird, ih, hs]
      ring

theorem UnitPoissonCountLaw.iidSum_directional_moments {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) (n : ℕ) :
    (∫ y, ⟪e, y⟫ ^ 2 ∂iidSumLaw (poissonFirstJumpLaw μ config) n) =
        (n : ℝ) * poissonDirectionalMoment μ config e 2 ∧
    (∫ y, ⟪e, y⟫ ^ 4 ∂iidSumLaw (poissonFirstJumpLaw μ config) n) ≤
        67 * (n : ℝ) ^ 2 * poissonDirectionalMoment μ config e 2 ^ 2 := by
  have := hProcess.firstJumpLaw_probability
  have hi (q : ℕ) (hq : q ≤ 4) :=
    hProcess.integrable_firstJump_inner_pow (by omega) (hq.trans hd) e
  have hm : (∫ y, ⟪e, y⟫ ∂poissonFirstJumpLaw μ config) = 0 := by
    simpa only [poissonDirectionalMoment, pow_one] using
      hProcess.firstJump_directional_mean_zero (by omega) e
  have ht := hProcess.firstJump_directional_third_zero (by omega) e
  refine ⟨iidSum_inner_second _ e (fun q hq => hi q (by omega)) hm n, ?_⟩
  rw [iidSum_inner_fourth _ e hi hm ht n]
  have hb := mul_le_mul_of_nonneg_left (hProcess.firstJump_directional_fourth_le hd he)
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  change (n : ℝ) * poissonDirectionalMoment μ config e 4 +
    3 * (n : ℝ) * ((n : ℝ) - 1) * poissonDirectionalMoment μ config e 2 ^ 2 ≤ _
  by_cases hn : n = 0
  · subst n; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hc := mul_nonneg (by nlinarith [sq_nonneg (n : ℝ)] :
      0 ≤ (n : ℝ) ^ 2 - n) (sq_nonneg (poissonDirectionalMoment μ config e 2))
    nlinarith

theorem UnitPoissonCountLaw.iidSum_isometry {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (T : Space d ≃ₗᵢ[ℝ] Space d) (n : ℕ) :
    (iidSumLaw (poissonFirstJumpLaw μ config) n).map T =
      iidSumLaw (poissonFirstJumpLaw μ config) n := by
  have := hProcess.firstJumpLaw_probability
  induction n with
  | zero => simp [iidSumLaw]
  | succ n ih =>
      have := iidSumLaw_probability (poissonFirstJumpLaw μ config) n
      change ((poissonFirstJumpLaw μ config) ∗ iidSumLaw (poissonFirstJumpLaw μ config) n).map T = _
      have hmap := Measure.map_conv_continuousLinearMap
        (μ := poissonFirstJumpLaw μ config) (ν := iidSumLaw (poissonFirstJumpLaw μ config) n)
        T.toContinuousLinearEquiv.toContinuousLinearMap
      change ((poissonFirstJumpLaw μ config) ∗ iidSumLaw (poissonFirstJumpLaw μ config) n).map T =
        ((poissonFirstJumpLaw μ config).map T) ∗
          ((iidSumLaw (poissonFirstJumpLaw μ config) n).map T) at hmap
      rw [hmap]
      rw [hProcess.firstJumpLaw_isometry hd T, ih]
      rfl

end Capacity
