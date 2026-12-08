import Capacity.PoissonRadialMoments
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Directional moments needed by the initial-block probability estimate.
Every stochastic conclusion is specialized to the original Poisson count
laws; rotational invariance is discharged by PoissonFirstJumpIsotropy. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped RealInnerProductSpace

namespace Capacity

def poissonDirectionalMoment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (e : Space d) (q : ℕ) : ℝ :=
  ∫ y, ⟪e, y⟫ ^ q ∂poissonFirstJumpLaw μ config

theorem UnitPoissonCountLaw.directionalMoment_eq_of_norm_eq {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {a b : Space d} (hab : ‖a‖ = ‖b‖) (q : ℕ) :
    poissonDirectionalMoment μ config a q = poissonDirectionalMoment μ config b q := by
  let T := (ℝ ∙ (a - b))ᗮ.reflection
  have hT : T a = b := Submodule.reflection_sub hab
  have hf : Measurable (fun y : Space d => ⟪b, y⟫ ^ q) := by fun_prop
  unfold poissonDirectionalMoment
  calc
    _ = ∫ y, ⟪b, T y⟫ ^ q ∂poissonFirstJumpLaw μ config := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        change ⟪a, y⟫ ^ q = ⟪b, T y⟫ ^ q
        rw [← hT, T.inner_map_map])
    _ = ∫ y, ⟪b, y⟫ ^ q ∂(poissonFirstJumpLaw μ config).map T :=
      (integral_map T.continuous.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [hProcess.firstJumpLaw_isometry hd T]

theorem poissonDirectionalMoment_smul {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (e : Space d) (q : ℕ) (c : ℝ) :
    poissonDirectionalMoment μ config (c • e) q = c ^ q * poissonDirectionalMoment μ config e q := by
  unfold poissonDirectionalMoment
  simp_rw [real_inner_smul_left, mul_pow]
  exact integral_const_mul _ _

theorem UnitPoissonCountLaw.directionalMoment_eq_norm_mul {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (u : Space d) {e : Space d} (he : ‖e‖ = 1) (q : ℕ) :
    poissonDirectionalMoment μ config u q = ‖u‖ ^ q * poissonDirectionalMoment μ config e q := by
  calc
    _ = poissonDirectionalMoment μ config (‖u‖ • e) q :=
      hProcess.directionalMoment_eq_of_norm_eq hd (by simp [norm_smul, he]) q
    _ = _ := poissonDirectionalMoment_smul μ config e q ‖u‖

theorem UnitPoissonCountLaw.integrable_firstJump_inner_pow {d q : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (hq : q ≤ d) (e : Space d) :
    Integrable (fun y => ⟪e, y⟫ ^ q) (poissonFirstJumpLaw μ config) := by
  obtain ⟨r0, hr0, hv⟩ := exists_ball_radius_of_volume hd (M := 1) zero_lt_one
  rw [ENNReal.ofReal_one] at hv
  have hmajor := (hProcess.integrable_firstJump_norm_pow hd hr0 hv hq).const_mul (‖e‖ ^ q)
  apply hmajor.mono' (by fun_prop)
  exact Filter.Eventually.of_forall (fun y => by
    rw [norm_pow, Real.norm_eq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm e y) q)

/-- Exact directional second moment, including integrability derived from
the model rather than imposed as a moment premise. -/
theorem UnitPoissonCountLaw.firstJump_directional_second_moment {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 2 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) :
    (d : ℝ) * poissonDirectionalMoment μ config e 2 =
      ∫ y : Space d, ‖y‖ ^ 2 ∂poissonFirstJumpLaw μ config := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hi (i : Fin d) := hProcess.integrable_firstJump_inner_pow (by omega) hd (b i)
  have hs (i : Fin d) : poissonDirectionalMoment μ config (b i) 2 =
      poissonDirectionalMoment μ config e 2 :=
    hProcess.directionalMoment_eq_of_norm_eq (by omega) ((b.norm_eq_one i).trans he.symm) 2
  calc
    _ = ∑ i : Fin d, poissonDirectionalMoment μ config (b i) 2 := by simp [hs]
    _ = ∫ y, ∑ i : Fin d, ⟪b i, y⟫ ^ 2 ∂poissonFirstJumpLaw μ config :=
      (integral_finsetSum _ (fun i _ => hi i)).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall b.sum_sq_inner_right)

theorem UnitPoissonCountLaw.integrable_firstJump_inner_sq_mul_sq {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d) (a b : Space d) :
    Integrable (fun y => ⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2) (poissonFirstJumpLaw μ config) := by
  have ha := hProcess.integrable_firstJump_inner_pow (by omega) hd a
  have hb := hProcess.integrable_firstJump_inner_pow (by omega) hd b
  apply (ha.add hb).mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  change ⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2 ≤ ⟪a, y⟫ ^ 4 + ⟪b, y⟫ ^ 4
  nlinarith [sq_nonneg (⟪a, y⟫ ^ 2 - ⟪b, y⟫ ^ 2), sq_nonneg (⟪a, y⟫ ^ 2 + ⟪b, y⟫ ^ 2)]

theorem UnitPoissonCountLaw.firstJump_orthogonal_cross_fourth {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {a b e : Space d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (he : ‖e‖ = 1)
    (hab : ⟪a, b⟫ = 0) :
    3 * (∫ y, ⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2 ∂poissonFirstJumpLaw μ config) =
      poissonDirectionalMoment μ config e 4 := by
  have hi (u : Space d) := hProcess.integrable_firstJump_inner_pow (by omega) hd u
  have hc := hProcess.integrable_firstJump_inner_sq_mul_sq hd a b
  have hplus : ‖a + b‖ ^ 4 = 4 := by
    have hs : ‖a + b‖ ^ 2 = 2 := by rw [norm_add_sq_real, ha, hb, hab]; norm_num
    nlinarith [sq_nonneg (‖a + b‖ ^ 2 - 2)]
  have hminus : ‖a - b‖ ^ 4 = 4 := by
    have hs : ‖a - b‖ ^ 2 = 2 := by rw [norm_sub_sq_real, ha, hb, hab]; norm_num
    nlinarith [sq_nonneg (‖a - b‖ ^ 2 - 2)]
  have hpoly : poissonDirectionalMoment μ config (a + b) 4 +
      poissonDirectionalMoment μ config (a - b) 4 =
      2 * poissonDirectionalMoment μ config a 4 +
      12 * (∫ y, ⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2 ∂poissonFirstJumpLaw μ config) +
      2 * poissonDirectionalMoment μ config b 4 := by
    unfold poissonDirectionalMoment
    rw [← integral_add (hi (a + b)) (hi (a - b))]
    have hid (y : Space d) : ⟪a + b, y⟫ ^ 4 + ⟪a - b, y⟫ ^ 4 =
        2 * ⟪a, y⟫ ^ 4 + 12 * (⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2) + 2 * ⟪b, y⟫ ^ 4 := by
      rw [inner_add_left, inner_sub_left]
      ring
    simp_rw [hid]
    have hicomb : Integrable (fun y => 2 * ⟪a, y⟫ ^ 4 +
        12 * (⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2)) (poissonFirstJumpLaw μ config) :=
      ((hi a).const_mul 2).add (hc.const_mul 12)
    rw [integral_add hicomb ((hi b).const_mul 2),
      integral_add ((hi a).const_mul 2) (hc.const_mul 12)]
    simp only [integral_const_mul]
  rw [hProcess.directionalMoment_eq_norm_mul (by omega) (a + b) he,
    hProcess.directionalMoment_eq_norm_mul (by omega) (a - b) he,
    hProcess.directionalMoment_eq_of_norm_eq (by omega) (ha.trans he.symm),
    hProcess.directionalMoment_eq_of_norm_eq (by omega) (hb.trans he.symm),
    hplus, hminus] at hpoly
  linarith

/-- The exact fourth-moment identity follows by expanding in an orthonormal
basis and comparing the two directions a+b and a-b. -/
theorem UnitPoissonCountLaw.firstJump_directional_fourth_moment {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) :
    (d : ℝ) * ((d : ℝ) + 2) * poissonDirectionalMoment μ config e 4 =
      3 * (∫ y : Space d, ‖y‖ ^ 4 ∂poissonFirstJumpLaw μ config) := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let M := poissonDirectionalMoment μ config e 4
  have hi (i j : Fin d) := hProcess.integrable_firstJump_inner_sq_mul_sq hd (b i) (b j)
  have hcross (i j : Fin d) :
      3 * (∫ y, ⟪b i, y⟫ ^ 2 * ⟪b j, y⟫ ^ 2 ∂poissonFirstJumpLaw μ config) =
        M + if i = j then 2 * M else 0 := by
    by_cases hij : i = j
    · subst j
      have heq (y : Space d) : ⟪b i, y⟫ ^ 2 * ⟪b i, y⟫ ^ 2 = ⟪b i, y⟫ ^ 4 := by ring
      simp_rw [heq]
      change 3 * poissonDirectionalMoment μ config (b i) 4 = _
      rw [hProcess.directionalMoment_eq_of_norm_eq (by omega)
        ((b.norm_eq_one i).trans he.symm)]
      simp only [ite_true]
      dsimp [M]
      ring
    · rw [if_neg hij, add_zero]
      exact hProcess.firstJump_orthogonal_cross_fourth hd (b.norm_eq_one i)
        (b.norm_eq_one j) he (b.orthonormal.inner_eq_zero hij)
  have hnorm (y : Space d) : ‖y‖ ^ 4 =
      ∑ i : Fin d, ∑ j : Fin d, ⟪b i, y⟫ ^ 2 * ⟪b j, y⟫ ^ 2 := by
    rw [← Finset.sum_mul_sum, b.sum_sq_inner_right]
    ring
  have hint : (∫ y : Space d, ‖y‖ ^ 4 ∂poissonFirstJumpLaw μ config) =
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ y, ⟪b i, y⟫ ^ 2 * ⟪b j, y⟫ ^ 2 ∂poissonFirstJumpLaw μ config := by
    simp_rw [hnorm]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j _ => hi i j)
  rw [hint, Finset.mul_sum]
  simp_rw [Finset.mul_sum, hcross]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  dsimp [M]
  ring

/-- A strictly positive directional variance, with no nondegeneracy
assumption beyond the original Poisson laws. -/
theorem UnitPoissonCountLaw.firstJump_directional_second_pos {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 2 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) : 0 < poissonDirectionalMoment μ config e 2 := by
  obtain ⟨r0, hr0, hv⟩ := exists_ball_radius_of_volume (by omega : 0 < d) (M := 1) zero_lt_one
  rw [ENNReal.ofReal_one] at hv
  have hl := hProcess.firstJump_norm_moment_lower (by omega) hr0 hv hd
  rw [← hProcess.firstJump_directional_second_moment hd he] at hl
  have hp : 0 < (d : ℝ) * poissonDirectionalMoment μ config e 2 :=
    (mul_pos (Real.exp_pos _) (sq_pos_of_pos hr0)).trans_le hl
  exact pos_of_mul_pos_right hp (Nat.cast_nonneg d)

/-- The kurtosis bound needed in the initial-block argument, fully derived
from the model, radial moments and spatial isotropy. -/
theorem UnitPoissonCountLaw.firstJump_directional_fourth_le {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) :
    poissonDirectionalMoment μ config e 4 ≤ 64 * poissonDirectionalMoment μ config e 2 ^ 2 := by
  obtain ⟨r0, hr0, hv⟩ := exists_ball_radius_of_volume (by omega : 0 < d) (M := 1) zero_lt_one
  rw [ENNReal.ofReal_one] at hv
  let A := poissonDirectionalMoment μ config e 2
  let B := poissonDirectionalMoment μ config e 4
  have hA : 0 < A := hProcess.firstJump_directional_second_pos (by omega) he
  have hB : 0 ≤ B := integral_nonneg (fun y => by positivity)
  have hdim : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hl := hProcess.firstJump_norm_moment_lower (by omega) hr0 hv (q := 2) (by omega)
  rw [← hProcess.firstJump_directional_second_moment (by omega) he] at hl
  have hexp : (1 / 3 : ℝ) ≤ Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
  have hr2 : r0 ^ 2 ≤ 3 * (d : ℝ) * A := by
    have := mul_le_mul_of_nonneg_right hexp (sq_nonneg r0)
    dsimp [A]
    nlinarith
  have hr4 : r0 ^ 4 ≤ 9 * (d : ℝ) ^ 2 * A ^ 2 := by
    have hh := pow_le_pow_left₀ (sq_nonneg r0) hr2 2
    nlinarith
  have hu := hProcess.firstJump_norm_moment_upper (by omega) hr0 hv (q := 4) hd
  have hid := hProcess.firstJump_directional_fourth_moment hd he
  have hBbound : (d : ℝ) ^ 2 * B ≤ 6 * r0 ^ 4 := by
    have hcorr : 0 ≤ 2 * (d : ℝ) * B := by positivity
    dsimp [B] at *
    nlinarith
  have hdiff : (d : ℝ) ^ 2 * (B - 64 * A ^ 2) ≤ 0 := by
    nlinarith [sq_nonneg ((d : ℝ) * A)]
  have h := nonpos_of_mul_nonpos_right hdiff (sq_pos_of_pos hdim)
  exact sub_nonpos.mp h

theorem UnitPoissonCountLaw.firstJump_directional_mean_zero {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (e : Space d) :
    poissonDirectionalMoment μ config e 1 = 0 := by
  have h := hProcess.directionalMoment_eq_of_norm_eq hd
    (a := e) (b := (-1 : ℝ) • e) (by simp) 1
  rw [poissonDirectionalMoment_smul] at h
  norm_num at h
  linarith

theorem UnitPoissonCountLaw.firstJump_directional_third_zero {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (e : Space d) :
    poissonDirectionalMoment μ config e 3 = 0 := by
  have h := hProcess.directionalMoment_eq_of_norm_eq hd
    (a := e) (b := (-1 : ℝ) • e) (by simp) 3
  rw [poissonDirectionalMoment_smul] at h
  norm_num at h
  linarith

end Capacity
