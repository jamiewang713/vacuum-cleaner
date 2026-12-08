import Capacity.BrownianConfinementBlocks
import Capacity.BrownianEuclideanMaximal

/-! A dimension-explicit Brownian confinement lower bound. The fresh
coordinate events are independent; their deterministic-time recentering
cost is 16^(-number of blocks times dimension). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : Fin d → ℝ≥0 → Ω → ℝ}

theorem brownian_family_recentering_lower
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (hcont : ∀ i ω, Continuous (fun t ↦ B i t ω))
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (x : Fin d → ℝ) (k : ℕ) :
    (1 / 16 : ℝ) ^ (k * d) ≤
      P.real (⋂ i : Fin d, brownianRecenteringBlocks (B i) Δ (x i) k) := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  have hm (i : Fin d) : MeasurableSet[MeasurableSpace.comap (fun ω t ↦ B i t ω) inferInstance]
      (brownianRecenteringBlocks (B i) Δ (x i) k) := by
    have he t : @Measurable Ω ℝ
        (MeasurableSpace.comap (fun ω t ↦ B i t ω) inferInstance) _ (B i t) :=
      (measurable_pi_apply t).comp (comap_measurable (fun ω t ↦ B i t ω))
    exact brownianPast_le (mΩ := MeasurableSpace.comap (fun ω t ↦ B i t ω) inferInstance)
      he _ _ (brownianRecenteringBlocks_measurable_past (hcont i) Δ (x i) k)
  have hind := ((iIndepFun_iff_iIndep _ _ _).mp hB.independent_coordinates).meas_iInter hm
  have heq : P.real (⋂ i : Fin d, brownianRecenteringBlocks (B i) Δ (x i) k) =
      ∏ i : Fin d, P.real (brownianRecenteringBlocks (B i) Δ (x i) k) := by
    simp only [Measure.real, hind, ENNReal.toReal_prod]
  rw [heq, pow_mul]
  calc
    _ = ∏ _i : Fin d, (1 / 16 : ℝ) ^ k := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ ↦ by positivity) (fun i _ ↦
      brownian_recentering_blocks_lower (hB.coordinate i) (hBm i) (hcont i) hΔ (x i) k)

/-- The estimate includes the full continuous interval and allows an
arbitrary deterministic starting point in the central coordinate box. -/
theorem brownian_family_box_confinement_lower
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (x : Fin d → ℝ)
    (hx : ∀ i, |x i| ≤ Real.sqrt Δ) (k : ℕ) :
    (1 / 16 : ℝ) ^ (k * d) ≤
      P.real {ω | ∀ i : Fin d, ∀ s ∈ Icc 0 ((k : ℝ≥0) * Δ),
        |x i + B i s ω| ≤ 5 * Real.sqrt Δ} := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  obtain ⟨C, hC, hCm, hCc, heq⟩ := brownian_family_continuous_version hB hBm
  have hzero : ∀ᵐ ω ∂P, ∀ i, C i 0 ω = 0 :=
    ae_all_iff.mpr fun i ↦ (hC.coordinate i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hsub : (⋂ i : Fin d, brownianRecenteringBlocks (C i) Δ (x i) k) ≤ᵐ[P]
      {ω | ∀ i : Fin d, ∀ s ∈ Icc 0 ((k : ℝ≥0) * Δ), |x i + B i s ω| ≤ 5 * Real.sqrt Δ} := by
    filter_upwards [hzero, heq] with ω hz he
    intro hω i s hs
    rw [← he i s]
    exact (brownianRecenteringBlocks_geometry (hx i) (hz i) (mem_iInter.mp hω i)).2 s hs
  exact (brownian_family_recentering_lower hC hCm hCc hΔ x k).trans
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub))

/-- Confinement of the actual Euclidean norm, with an explicit block
count. No confinement probability or restart estimate is a premise. -/
theorem euclidean_brownian_confinement_lower
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (hVm : ∀ t, Measurable (V t))
    {Δ T : ℝ≥0} (hΔ : 0 < Δ) {k : ℕ} (hT : T ≤ (k : ℝ≥0) * Δ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ i, |x i| ≤ Real.sqrt Δ)
    {b : ℝ} (hb : 0 ≤ b) (hbudget : 25 * (d : ℝ) * Δ ≤ b ^ 2) :
    (1 / 16 : ℝ) ^ (k * d) ≤ P.real {ω | ∀ s ∈ Icc 0 T, ‖x + V s ω‖ ≤ b} := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hB := brownian_family_of_euclidean hG hmean hcov hcont
  have hBm i t : Measurable (fun ω ↦ V t ω i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp (hVm t)
  apply (brownian_family_box_confinement_lower hB hBm hΔ (fun i ↦ x i) hx k).trans
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  intro ω hω s hs
  apply (sq_le_sq₀ (norm_nonneg _) hb).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d, 25 * (Δ : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hω i s ⟨hs.1, hs.2.trans hT⟩
      have hsq := mul_self_le_mul_self (abs_nonneg _) hi
      norm_num [sq_abs, ← pow_two, mul_pow, Real.sq_sqrt Δ.coe_nonneg] at hsq
      exact hsq
    _ = 25 * (d : ℝ) * Δ := by simp; ring
    _ ≤ b ^ 2 := hbudget

/-- For coordinate variance `sigma^2 <= M`, confinement in a ball of radius
`R/2` through time `2R^2` costs at most an explicit constant times `d^2`
in the exponent. The initial point lies in a smaller coordinate box. -/
theorem euclidean_brownian_diffusive_confinement_lower
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (hVm : ∀ t, Measurable (V t))
    (hd : 1 ≤ d) {M : ℕ} (hM : 1 ≤ M) {σ R : ℝ}
    (hσ : 0 < σ) (hv : σ ^ 2 ≤ M) (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, |x i| ≤ σ * (R / (10 * Real.sqrt ((M : ℝ) * d)))) :
    Real.exp (-(200 * (M : ℝ) * Real.log 16) * (d : ℝ) ^ 2) ≤
      P.real {ω | ∀ s ∈ Icc (0 : ℝ≥0) (Real.toNNReal (2 * R ^ 2)),
        ‖x + σ • V s ω‖ ≤ R / 2} := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt hd)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt hM)
  let Δ : ℝ≥0 := Real.toNNReal (R ^ 2 / (100 * (M : ℝ) * d))
  let k : ℕ := 200 * M * d
  have hΔcoe : (Δ : ℝ) = R ^ 2 / (100 * (M : ℝ) * d) := Real.coe_toNNReal _ (by positivity)
  have hΔ : 0 < Δ := by rw [← NNReal.coe_pos, hΔcoe]; positivity
  have hsqrt : Real.sqrt (Δ : ℝ) = R / (10 * Real.sqrt ((M : ℝ) * d)) := by
    rw [hΔcoe, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq_eq_abs, abs_of_pos hR]
    congr 1
    rw [show 100 * (M : ℝ) * d = 100 * ((M : ℝ) * d) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 100)]
    norm_num
  have htime : Real.toNNReal (2 * R ^ 2) ≤ (k : ℝ≥0) * Δ := by
    apply le_of_eq
    apply NNReal.coe_injective
    simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * R ^ 2), NNReal.coe_mul,
      NNReal.coe_natCast, hΔcoe, k, Nat.cast_mul, Nat.cast_ofNat]
    norm_num
    field_simp
    ring
  have hx' : ∀ i, |(σ⁻¹ • x) i| ≤ Real.sqrt Δ := by
    intro i
    rw [hsqrt]
    change |σ⁻¹ * x i| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hσ)]
    calc
      _ ≤ σ⁻¹ * (σ * (R / (10 * Real.sqrt ((M : ℝ) * d)))) :=
        mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.mpr hσ.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  have hbudget : 25 * (d : ℝ) * Δ ≤ (R / (2 * σ)) ^ 2 := by
    rw [hΔcoe]
    have he : 25 * (d : ℝ) * (R ^ 2 / (100 * (M : ℝ) * d)) = R ^ 2 / (4 * M) := by
      field_simp
      ring
    rw [he, div_pow, mul_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
    norm_num
    linarith
  have hlo := euclidean_brownian_confinement_lower hG hmean hcov hcont hVm
    hΔ htime (σ⁻¹ • x) hx' (show 0 ≤ R / (2 * σ) by positivity) hbudget
  have hprob : P.real {ω | ∀ s ∈ Icc (0 : ℝ≥0) (Real.toNNReal (2 * R ^ 2)),
      ‖σ⁻¹ • x + V s ω‖ ≤ R / (2 * σ)} ≤
      P.real {ω | ∀ s ∈ Icc (0 : ℝ≥0) (Real.toNNReal (2 * R ^ 2)),
        ‖x + σ • V s ω‖ ≤ R / 2} := by
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono
    intro ω hω s hs
    have he : x + σ • V s ω = σ • (σ⁻¹ • x + V s ω) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
    rw [he, norm_smul, Real.norm_of_nonneg hσ.le]
    calc
      _ ≤ σ * (R / (2 * σ)) := mul_le_mul_of_nonneg_left (hω s hs) hσ.le
      _ = R / 2 := by field_simp
  have hcost : Real.exp (-(200 * (M : ℝ) * Real.log 16) * (d : ℝ) ^ 2) =
      (1 / 16 : ℝ) ^ (k * d) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 16), ← Real.exp_nat_mul]
    congr 1
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    simp only [k, Nat.cast_mul, Nat.cast_ofNat]
    ring
  exact hcost ▸ hlo.trans hprob

end Capacity
