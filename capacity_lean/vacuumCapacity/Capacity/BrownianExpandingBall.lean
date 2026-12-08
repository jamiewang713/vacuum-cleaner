import Capacity.BrownianCubeBounds
import Capacity.BrownianEuclideanMaximal
import Capacity.KernelSeries

/-! Late integer-time returns to an expanding ball. Projection onto thirty
coordinates gives a summable endpoint bound, uniform in the center and horizon.
No return estimate or conditional probability is assumed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

theorem brownian_thirty_expanding_cube_endpoint_upper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin 30 → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B P)
    {t : ℝ≥0} (ht : 0 < t) (z : Fin 30 → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    P.real {ω | (fun i ↦ B i t ω) ∈ coordinateCube z (β * (t : ℝ) ^ (2 / 5 : ℝ))} ≤
      (2 * β) ^ 30 * (t : ℝ) ^ (-(3 : ℝ)) := by
  have htR : (0 : ℝ) < t := ht
  have hratio : 2 * (β * (t : ℝ) ^ (2 / 5 : ℝ)) / Real.sqrt t =
      (2 * β) * (t : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = (2 * β) * ((t : ℝ) ^ (2 / 5 : ℝ) / (t : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_sub htR]; norm_num
  have h := brownian_cube_endpoint_upper hB ht z
    (show 0 ≤ β * (t : ℝ) ^ (2 / 5 : ℝ) by positivity)
  have hpower : ((t : ℝ) ^ (-(1 / 10 : ℝ))) ^ (30 : ℕ) = (t : ℝ) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul t.coe_nonneg]
    norm_num
  rw [hratio, mul_pow, hpower] at h
  exact h

theorem brownian_thirty_expanding_cube_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin 30 → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B P)
    (z : Fin 30 → ℝ) {β : ℝ} (hβ : 0 ≤ β) {J : ℕ} (hJ : 0 < J) (H : ℕ) :
    P.real {ω | ∃ n : ℕ, J < n ∧ n ≤ H ∧
      (fun i ↦ B i n ω) ∈ coordinateCube z (β * (n : ℝ) ^ (2 / 5 : ℝ))} ≤
      (2 * β) ^ 30 / (2 * (J : ℝ) ^ 2) := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let E : ℕ → Set Ω := fun k ↦ {ω | (fun i ↦ B i ((k + J + 1 : ℕ) : ℝ≥0) ω) ∈
    coordinateCube z (β * ((k + J + 1 : ℕ) : ℝ) ^ (2 / 5 : ℝ))}
  have hsub : {ω | ∃ n : ℕ, J < n ∧ n ≤ H ∧
      (fun i ↦ B i n ω) ∈ coordinateCube z (β * (n : ℝ) ^ (2 / 5 : ℝ))} ⊆
      ⋃ k ∈ Finset.range (H + 1), E k := by
    rintro ω ⟨n, hn, hnH, he⟩
    have heq : n - J - 1 + J + 1 = n := by omega
    exact mem_iUnion.mpr ⟨n - J - 1, mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (by omega), by simpa only [E, heq, mem_ofPred_eq] using he⟩⟩
  have hendpoint k : P.real (E k) ≤
      (2 * β) ^ 30 * ((k + J + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) := by
    exact brownian_thirty_expanding_cube_endpoint_upper hB
      (by exact_mod_cast (show 0 < k + J + 1 by omega)) z hβ
  calc
    _ ≤ P.real (⋃ k ∈ Finset.range (H + 1), E k) :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    _ ≤ ∑ k ∈ Finset.range (H + 1), P.real (E k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (H + 1),
        (2 * β) ^ 30 * ((k + J + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) :=
      Finset.sum_le_sum (fun k _ ↦ hendpoint k)
    _ = (2 * β) ^ 30 * ∑ k ∈ Finset.range (H + 1),
        ((k + J + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * β) ^ 30 * ((J : ℝ) ^ (1 - (3 : ℝ)) / (3 - 1)) :=
      mul_le_mul_of_nonneg_left (rpow_tail_sum_le (by norm_num) hJ (H + 1)) (by positivity)
    _ = _ := by
      norm_num
      ring

theorem euclidean_brownian_expanding_ball_tail
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 30 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (start center : EuclideanSpace ℝ (Fin d)) {σ β : ℝ} (hσ : 0 < σ)
    (hβ : 0 ≤ β) {J : ℕ} (hJ : 0 < J) (H : ℕ) :
    P.real {ω | ∃ n : ℕ, J < n ∧ n ≤ H ∧
      ‖start + σ • V n ω - center‖ ≤ β * (n : ℝ) ^ (2 / 5 : ℝ)} ≤
      (2 * β / σ) ^ 30 / (2 * (J : ℝ) ^ 2) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let f : Fin 30 → Fin d := Fin.castLE hd
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun k : Fin d ↦ k.val) hij
  let z := σ⁻¹ • (center - start)
  have hB := (brownian_family_of_euclidean hG hmean hcov hcont).reindex f hf
  have h := brownian_thirty_expanding_cube_tail hB (fun i ↦ z (f i))
    (div_nonneg hβ hσ.le) hJ H
  rw [← mul_div_assoc] at h
  apply le_trans _ h
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  rintro ω ⟨n, hn, hnH, hnorm⟩
  refine ⟨n, hn, hnH, fun i ↦ ?_⟩
  have he : start + σ • V n ω - center = σ • (V n ω - z) := by
    dsimp [z]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
    module
  rw [he, norm_smul, Real.norm_of_nonneg hσ.le] at hnorm
  have hnorm' : ‖V n ω - z‖ ≤ (β / σ) * (n : ℝ) ^ (2 / 5 : ℝ) := by
    calc
      _ ≤ (β * (n : ℝ) ^ (2 / 5 : ℝ)) / σ :=
        (le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hnorm)
      _ = _ := by ring
  exact (PiLp.norm_apply_le (V n ω - z) (f i)).trans hnorm'

theorem expanding_tail_floor_bound {r A : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A) :
    A / (2 * (⌊r ^ (5 / 2 : ℝ)⌋₊ : ℝ) ^ 2) ≤ 2 * A * r ^ (-(5 : ℝ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let J : ℕ := ⌊r ^ (5 / 2 : ℝ)⌋₊
  have hx1 : 1 ≤ r ^ (5 / 2 : ℝ) := Real.one_le_rpow hr (by norm_num)
  have hJ1 : 1 ≤ J := Nat.le_floor (by simpa using hx1)
  have hJ1R : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hfloor := Nat.lt_floor_add_one (r ^ (5 / 2 : ℝ))
  change r ^ (5 / 2 : ℝ) < (J : ℝ) + 1 at hfloor
  have hxJ : r ^ (5 / 2 : ℝ) ≤ 2 * (J : ℝ) := by linarith
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hxJ 2
  have hp : (r ^ (5 / 2 : ℝ)) ^ (2 : ℕ) = r ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
  rw [hp] at hs
  have hden : 0 < 2 * (J : ℝ) ^ 2 := by positivity
  change A / (2 * (J : ℝ) ^ 2) ≤ _
  have hrpow : r ^ (-(5 : ℝ)) = (r ^ (5 : ℕ))⁻¹ := by norm_num [Real.rpow_neg hr0.le]
  rw [hrpow]
  rw [← div_eq_mul_inv, div_le_div_iff₀ hden (pow_pos hr0 5)]
  have hm := mul_le_mul_of_nonneg_left hs hA
  nlinarith

theorem euclidean_brownian_expanding_ball_after_radius
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 30 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (start center : EuclideanSpace ℝ (Fin d)) {σ σlo β r : ℝ}
    (hσlo : 0 < σlo) (hσ : σlo ≤ σ) (hβ : 0 ≤ β) (hr : 1 ≤ r) (H : ℕ) :
    P.real {ω | ∃ n : ℕ, ⌊r ^ (5 / 2 : ℝ)⌋₊ < n ∧ n ≤ H ∧
      ‖start + σ • V n ω - center‖ ≤ β * (n : ℝ) ^ (2 / 5 : ℝ)} ≤
      2 * (2 * β / σlo) ^ 30 * r ^ (-(5 : ℝ)) := by
  have hσpos : 0 < σ := hσlo.trans_le hσ
  have hJ : 0 < ⌊r ^ (5 / 2 : ℝ)⌋₊ := by
    have : 1 ≤ ⌊r ^ (5 / 2 : ℝ)⌋₊ :=
      Nat.le_floor (by simpa using Real.one_le_rpow hr (by norm_num : (0 : ℝ) ≤ 5 / 2))
    omega
  have h := euclidean_brownian_expanding_ball_tail hd hG hmean hcov hcont
    start center (hσlo.trans_le hσ) hβ hJ H
  have hcoef : (2 * β / σ) ^ 30 ≤ (2 * β / σlo) ^ 30 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) hσlo hσ) 30
  exact h.trans ((div_le_div_of_nonneg_right hcoef (by positivity)).trans
    (expanding_tail_floor_bound hr (by positivity)))

theorem inverse_fifth_error_strong_scale {d : ℕ} (hd : 1 ≤ d) {r C : ℝ}
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ r) (hC : C ≤ Real.exp (d : ℝ)) :
    C * r ^ (-(5 : ℝ)) ≤ Real.exp (-(d : ℝ) ^ 3) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : 0 < r := (Real.exp_pos _).trans_le hscale
  have hlr := Real.log_le_log (Real.exp_pos _) hscale
  rw [Real.log_exp] at hlr
  have hdecay : r ^ (-(5 : ℝ)) ≤ Real.exp (-5 * (d : ℝ) ^ 5) := by
    rw [Real.rpow_def_of_pos hr0]
    apply Real.exp_le_exp.mpr
    linarith
  have hd13 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hd1 (show 1 ≤ 3 by decide)
  have hd35 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 5 :=
    pow_le_pow_right₀ hd1 (show 3 ≤ 5 by decide)
  calc
    _ ≤ Real.exp (d : ℝ) * Real.exp (-5 * (d : ℝ) ^ 5) :=
      mul_le_mul hC hdecay (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((d : ℝ) - 5 * (d : ℝ) ^ 5) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ d by positivity])

theorem euclidean_brownian_expanding_ball_strong_scale
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 30 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (start center : EuclideanSpace ℝ (Fin d)) {σ σlo β r : ℝ}
    (hσlo : 0 < σlo) (hσ : σlo ≤ σ) (hβ : 0 ≤ β)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ r)
    (hcoef : 2 * (2 * β / σlo) ^ 30 ≤ Real.exp (d : ℝ)) (H : ℕ) :
    P.real {ω | ∃ n : ℕ, ⌊r ^ (5 / 2 : ℝ)⌋₊ < n ∧ n ≤ H ∧
      ‖start + σ • V n ω - center‖ ≤ β * (n : ℝ) ^ (2 / 5 : ℝ)} ≤
      Real.exp (-(d : ℝ) ^ 3) := by
  have hr : 1 ≤ r := (Real.one_le_exp (by positivity)).trans hscale
  exact (euclidean_brownian_expanding_ball_after_radius hd hG hmean hcov hcont
    start center hσlo hσ hβ hr H).trans
    (inverse_fifth_error_strong_scale (by omega) hscale hcoef)

end Capacity
