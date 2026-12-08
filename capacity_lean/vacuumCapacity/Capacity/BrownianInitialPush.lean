import Capacity.BrownianTranslatedAccess

/-! Quantitative initial access by a single Gaussian endpoint block. The
target displacement and variance range determine explicit dimension costs. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

theorem euclidean_brownian_initial_push_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 1 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    {σlo σhi σ r A : ℝ} (hlo : 0 < σlo) (hloσ : σlo ≤ σ) (hσhi : σ ≤ σhi)
    (hr : 0 < r) (hA : 0 ≤ A) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ≤ A * r)
    (t : ℝ≥0) (htlo : r ^ 2 ≤ t) (hthi : (t : ℝ) ≤ 25 * r ^ 2) :
    Real.exp (-brownianAccessCost (gaussianBoxDensityFloor ((A + 1) / σlo))
        (5 * σhi) * (d : ℝ) ^ 2) ≤
      P.real {ω | ‖σ • V t ω - v‖ ≤ r} := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hσ : 0 < σ := hlo.trans_le hloσ
  have hhi : 0 < σhi := hσ.trans_le hσhi
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
  have hsd1 : 1 ≤ Real.sqrt (d : ℝ) := by
    exact (Real.le_sqrt (by norm_num) hd0.le).mpr (by simpa using hd1)
  have ht : (0 : ℝ) < t := (sq_pos_of_pos hr).trans_le htlo
  have hst : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht
  have hrst : r ≤ Real.sqrt (t : ℝ) := (Real.le_sqrt hr.le ht.le).mpr htlo
  have hstupper : Real.sqrt (t : ℝ) ≤ 5 * r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 5 * r)).mp
    rw [Real.sq_sqrt ht.le]
    nlinarith
  let M : ℝ := (A + 1) / σlo
  let κ : ℝ := gaussianBoxDensityFloor M
  let q : Fin d → ℝ := fun i ↦ v i / σ
  let b : ℝ := r / (σ * Real.sqrt (d : ℝ))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hκ : 0 < κ := gaussianBoxDensityFloor_pos M
  have hb : 0 < b := by dsimp [b]; positivity
  have hstd : σlo * r ≤ σ * Real.sqrt (t : ℝ) := mul_le_mul hloσ hrst hr.le hσ.le
  have hnear i : |q i| + b ≤ M * Real.sqrt (t : ℝ) := by
    have hi : |v i| ≤ A * r := (PiLp.norm_apply_le v i).trans hv
    have hwidth : r / Real.sqrt (d : ℝ) ≤ r := (div_le_iff₀ hsd).mpr (by nlinarith)
    have hp : |v i| + r / Real.sqrt (d : ℝ) ≤ M * (σ * Real.sqrt (t : ℝ)) := by
      calc
        _ ≤ (A + 1) * r := by nlinarith
        _ = M * (σlo * r) := by dsimp [M]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hstd hM
    change |v i / σ| + r / (σ * Real.sqrt (d : ℝ)) ≤ _
    rw [abs_div, abs_of_pos hσ]
    have he : |v i| / σ + r / (σ * Real.sqrt (d : ℝ)) =
        (|v i| + r / Real.sqrt (d : ℝ)) / σ := by ring
    rw [he]
    exact (div_le_iff₀ hσ).mpr (by nlinarith [hp])
  have hB := brownian_family_of_euclidean hG hmean hcov hcont
  have hend := brownian_cube_endpoint_density_lower_of_radius hB (show 0 < t from ht)
    hM hκ le_rfl q hb hnear
  have htop : σ * Real.sqrt (t : ℝ) ≤ 5 * σhi * r := by
    have h := mul_le_mul hσhi hstupper (Real.sqrt_nonneg _) hhi.le
    nlinarith
  have hratio : 2 * κ / (5 * σhi * Real.sqrt (d : ℝ)) ≤ 2 * κ * b / Real.sqrt (t : ℝ) := by
    calc
      _ = (2 * κ * r) / ((5 * σhi * r) * Real.sqrt (d : ℝ)) := by field_simp
      _ ≤ (2 * κ * r) / ((σ * Real.sqrt (t : ℝ)) * Real.sqrt (d : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right htop (Real.sqrt_nonneg _))
      _ = _ := by dsimp [b]; ring
  have hprob : Real.exp (-brownianAccessCost κ (5 * σhi) * (d : ℝ) ^ 2) ≤
      P.real {ω | (fun i ↦ V t ω i) ∈ coordinateCube q b} := by
    apply (brownian_access_cost_lower hd hκ (by positivity : 0 < 5 * σhi)).trans
    calc
      _ ≤ (2 * κ * b / Real.sqrt (t : ℝ)) ^ d / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio d) (by norm_num)
      _ ≤ (2 * κ * b / Real.sqrt (t : ℝ)) ^ d := by
        have hn : 0 ≤ (2 * κ * b / Real.sqrt (t : ℝ)) ^ d := by positivity
        linarith
      _ ≤ _ := hend
  apply hprob.trans
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  intro ω hω
  have hi i : |(σ • V t ω - v) i| ≤ r / Real.sqrt (d : ℝ) := by
    have hh := hω i
    change |V t ω i - v i / σ| ≤ b at hh
    change |σ * V t ω i - v i| ≤ _
    have he : σ * V t ω i - v i = σ * (V t ω i - v i / σ) := by field_simp
    rw [he, abs_mul, abs_of_pos hσ]
    calc
      _ ≤ σ * b := mul_le_mul_of_nonneg_left hh hσ.le
      _ = _ := by dsimp [b]; field_simp
  apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d, (r / Real.sqrt (d : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
      simpa only [sq_abs] using h
    _ = r ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow, Real.sq_sqrt hd0.le]
      field_simp

/-- From a point within 2r of the local center, reach a fixed radius-r
remote region by ceil(20r^2). The shift is deterministic, so this event
can be combined with independent later Brownian increments. -/
theorem euclidean_brownian_initial_remote_push_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 1 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    {σlo σhi σ r A : ℝ} (hlo : 0 < σlo) (hloσ : σlo ≤ σ) (hσhi : σ ≤ σhi)
    (hr : 1 ≤ r) (hA : 0 ≤ A) (start center : EuclideanSpace ℝ (Fin d))
    (hstart : ‖center - start‖ ≤ 2 * r) :
    let N : ℕ := ⌈20 * r ^ 2⌉₊
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ ((A + 4) * r)
    Real.exp (-brownianAccessCost (gaussianBoxDensityFloor ((A + 5) / σlo))
        (5 * σhi) * (d : ℝ) ^ 2) ≤
      P.real {ω | ‖σ • V N ω - v‖ ≤ r ∧
        A * r ≤ |(center - (start + σ • V N ω)) ⟨0, by omega⟩|} := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let N : ℕ := ⌈20 * r ^ 2⌉₊
  let i : Fin d := ⟨0, by omega⟩
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i ((A + 4) * r)
  change _ ≤ P.real {ω | ‖σ • V N ω - v‖ ≤ r ∧ A * r ≤ |(center - (start + σ • V N ω)) i|}
  have hr0 : 0 < r := by linarith
  have htime : r ^ 2 ≤ (N : ℝ) ∧ (N : ℝ) ≤ 25 * r ^ 2 := by
    have hloN : 20 * r ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hhiN := Nat.ceil_lt_add_one (show 0 ≤ 20 * r ^ 2 by positivity)
    change (N : ℝ) < 20 * r ^ 2 + 1 at hhiN
    constructor <;> nlinarith
  have hv : ‖v‖ ≤ (A + 4) * r := by
    simp [v, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ A + 4 by positivity), abs_of_pos hr0]
  have h := euclidean_brownian_initial_push_lower hd hG hmean hcov hcont hlo hloσ hσhi
    hr0 (show 0 ≤ A + 4 by positivity) v hv (N : ℝ≥0) htime.1 htime.2
  have he : (A + 4 + 1) / σlo = (A + 5) / σlo := by ring
  rw [he] at h
  apply h.trans
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  intro ω hω
  refine ⟨hω, ?_⟩
  have herr : |(σ • V N ω - v) i| ≤ r := (PiLp.norm_apply_le _ i).trans hω
  have hc : |(center - start) i| ≤ 2 * r := (PiLp.norm_apply_le _ i).trans hstart
  have hvi : v i = (A + 4) * r := by simp [v]
  change |σ * V N ω i - v i| ≤ r at herr
  rw [hvi] at herr
  change |center i - start i| ≤ 2 * r at hc
  change A * r ≤ |center i - (start i + σ * V N ω i)|
  rw [abs_sub_comm]
  apply le_trans _ (le_abs_self _)
  have hp := abs_le.mp herr
  have hcp := abs_le.mp hc
  nlinarith

end Capacity
