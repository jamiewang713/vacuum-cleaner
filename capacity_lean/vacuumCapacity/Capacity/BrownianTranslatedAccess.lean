import Capacity.BrownianJointAccessDimension

/-! The joint endpoint and local-exclusion estimate in the spatial and
variance normalization used by the cleaner comparison. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

def brownianAccessCost (κ K : ℝ) : ℝ :=
  2 + |Real.log (2 * κ)| + |Real.log K|

theorem brownian_access_cost_lower {d : ℕ} (hd : 1 ≤ d) {κ K : ℝ}
    (hκ : 0 < κ) (hK : 0 < K) :
    Real.exp (-brownianAccessCost κ K * (d : ℝ) ^ 2) ≤
      (2 * κ / (K * Real.sqrt (d : ℝ))) ^ d / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  let b : ℝ := 2 * κ / (K * Real.sqrt (d : ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  have hlog : Real.log b = Real.log (2 * κ) - Real.log K - Real.log (d : ℝ) / 2 := by
    dsimp only [b]
    rw [Real.log_div (by positivity : 2 * κ ≠ 0) (by positivity : K * Real.sqrt (d : ℝ) ≠ 0),
      Real.log_mul hK.ne' (Real.sqrt_pos.mpr hd0).ne', Real.log_sqrt hd0.le]
    ring
  have hlo : -(|Real.log (2 * κ)| + |Real.log K|) - (d : ℝ) / 2 ≤ Real.log b := by
    rw [hlog]
    linarith [neg_abs_le (Real.log (2 * κ)), le_abs_self (Real.log K), Real.log_le_self hd0.le]
  have hmul := mul_le_mul_of_nonneg_left hlo hd0.le
  have hdim := mul_le_mul_of_nonneg_left hdd
    (show 0 ≤ |Real.log (2 * κ)| + |Real.log K| by positivity)
  have hexponent : -brownianAccessCost κ K * (d : ℝ) ^ 2 ≤
      (d : ℝ) * Real.log b - Real.log 2 := by
    dsimp [brownianAccessCost]
    have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith
  calc
    _ ≤ Real.exp ((d : ℝ) * Real.log b - Real.log 2) := Real.exp_le_exp.mpr hexponent
    _ = b ^ d / 2 := by rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hb, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem euclidean_brownian_translated_access_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 3 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) (hVm : ∀ t, Measurable (V t))
    (start center target : EuclideanSpace ℝ (Fin d))
    {σ M r w D : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (hr : 4 * σ ≤ r) (hw : 0 < w) (hrw : r ≤ w) (hD : 0 < D)
    (hremote : brownianRemoteFactor ((gaussianBoxDensityFloor M) ^ 3 / 131072) * r ≤
      |(center - start) ⟨0, by omega⟩|)
    (hfar : D ≤ |(target - center) ⟨0, by omega⟩|) (hsmall : 2 * (w + r) ≤ D)
    {N : ℕ} (hN : 0 < N) (hsep : σ * Real.sqrt (N : ℝ) ≤ 4 * D)
    (hnear : ∀ i, |(target - start) i| + w ≤ M * σ * Real.sqrt (N : ℝ)) :
    (2 * gaussianBoxDensityFloor M * w / (σ * Real.sqrt (N : ℝ))) ^ d / 2 ≤
      P.real {ω | (∀ i, |(start + σ • V N ω - target) i| ≤ w) ∧
        ∀ n : ℕ, n ≤ N → r < ‖start + σ • V n ω - center‖} := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let z : EuclideanSpace ℝ (Fin d) := σ⁻¹ • (center - start)
  let q : EuclideanSpace ℝ (Fin d) := σ⁻¹ • (target - start)
  have hz (i : Fin d) : |z i| = |(center - start) i| / σ := by
    change |σ⁻¹ * (center - start) i| = _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hσ)]
    ring
  have hq (i : Fin d) : |q i| = |(target - start) i| / σ := by
    change |σ⁻¹ * (target - start) i| = _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hσ)]
    ring
  have hdiff (i : Fin d) : |q i - z i| = |(target - center) i| / σ := by
    change |σ⁻¹ * (target - start) i - σ⁻¹ * (center - start) i| = _
    rw [← mul_sub]
    have he : (target - start) i - (center - start) i = (target - center) i := by
      change (target i - start i) - (center i - start i) = target i - center i
      ring
    rw [he, abs_mul, abs_of_pos (inv_pos.mpr hσ)]
    ring
  have hr' : 4 ≤ r / σ := (le_div_iff₀ hσ).mpr hr
  have hremote' : brownianRemoteFactor ((gaussianBoxDensityFloor M) ^ 3 / 131072) *
      (r / σ) ≤ |z ⟨0, by omega⟩| := by
    rw [hz]
    simpa only [mul_div_assoc] using (div_le_div_of_nonneg_right hremote hσ.le)
  have hfar' : D / σ ≤ |q ⟨0, by omega⟩ - z ⟨0, by omega⟩| := by
    rw [hdiff]
    exact div_le_div_of_nonneg_right hfar hσ.le
  have hsmall' : 2 * (w / σ + r / σ) ≤ D / σ := by
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsmall hσ.le
  have hsep' : Real.sqrt (N : ℝ) ≤ 4 * (D / σ) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hsep)
  have hnear' i : |q i| + w / σ ≤ M * Real.sqrt (N : ℝ) := by
    rw [hq, ← add_div]
    apply (div_le_iff₀ hσ).mpr
    nlinarith [hnear i]
  have h := euclidean_brownian_ball_avoiding_endpoint_lower_of_density hd hG hmean hcov
    hcont hVm hM (gaussianBoxDensityFloor_pos M) le_rfl z q hr'
    (div_pos hw hσ) (div_le_div_of_nonneg_right hrw hσ.le) (div_pos hD hσ)
    hremote' hfar' hsmall' hN hsep' hnear'
  have hbound : (2 * gaussianBoxDensityFloor M * (w / σ) / Real.sqrt (N : ℝ)) ^ d / 2 =
      (2 * gaussianBoxDensityFloor M * w / (σ * Real.sqrt (N : ℝ))) ^ d / 2 := by
    congr 2
    ring
  rw [hbound] at h
  apply h.trans
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  intro ω hω
  have he (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
      start + σ • V n ω - v = σ • (V n ω - σ⁻¹ • (v - start)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
    module
  refine ⟨fun i ↦ ?_, fun n hn ↦ ?_⟩
  · rw [he]
    change |σ * (V N ω i - q i)| ≤ w
    rw [abs_mul, abs_of_pos hσ]
    have hh := (le_div_iff₀ hσ).mp (hω.1 i)
    simpa only [mul_comm] using hh
  · rw [he, norm_smul, Real.norm_of_nonneg hσ.le]
    have hh := (div_lt_iff₀ hσ).mp (hω.2 n hn)
    simpa only [mul_comm] using hh

/-- In boxes whose width is a fixed multiple of diffusion length divided
by sqrt(d), the joint probability has the required exp(-C*d^2) lower bound.
All constants are explicit and independent of d when M and K are fixed. -/
theorem euclidean_brownian_translated_access_exp_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 3 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) (hVm : ∀ t, Measurable (V t))
    (start center target : EuclideanSpace ℝ (Fin d))
    {σ M r w D K : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M) (hK : 0 < K)
    (hr : 4 * σ ≤ r) (hw : 0 < w) (hrw : r ≤ w) (hD : 0 < D)
    (hremote : brownianRemoteFactor ((gaussianBoxDensityFloor M) ^ 3 / 131072) * r ≤
      |(center - start) ⟨0, by omega⟩|)
    (hfar : D ≤ |(target - center) ⟨0, by omega⟩|) (hsmall : 2 * (w + r) ≤ D)
    {N : ℕ} (hN : 0 < N) (hsep : σ * Real.sqrt (N : ℝ) ≤ 4 * D)
    (hnear : ∀ i, |(target - start) i| + w ≤ M * σ * Real.sqrt (N : ℝ))
    (hwidth : σ * Real.sqrt (N : ℝ) ≤ K * w * Real.sqrt (d : ℝ)) :
    Real.exp (-brownianAccessCost (gaussianBoxDensityFloor M) K * (d : ℝ) ^ 2) ≤
      P.real {ω | (∀ i, |(start + σ • V N ω - target) i| ≤ w) ∧
        ∀ n : ℕ, n ≤ N → r < ‖start + σ • V n ω - center‖} := by
  have hκ := gaussianBoxDensityFloor_pos M
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hratio : 2 * gaussianBoxDensityFloor M / (K * Real.sqrt (d : ℝ)) ≤
      2 * gaussianBoxDensityFloor M * w / (σ * Real.sqrt (N : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity : 0 < K * Real.sqrt (d : ℝ))
      (by positivity : 0 < σ * Real.sqrt (N : ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hwidth (show 0 ≤ 2 * gaussianBoxDensityFloor M by positivity)]
  calc
    _ ≤ (2 * gaussianBoxDensityFloor M / (K * Real.sqrt (d : ℝ))) ^ d / 2 :=
      brownian_access_cost_lower (by omega) hκ hK
    _ ≤ (2 * gaussianBoxDensityFloor M * w / (σ * Real.sqrt (N : ℝ))) ^ d / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio d) (by norm_num)
    _ ≤ _ := euclidean_brownian_translated_access_lower hd hG hmean hcov hcont hVm
      start center target hσ hM hr hw hrw hD hremote hfar hsmall hN hsep hnear

end Capacity
