import Capacity.BrownianRouteScales

/-! A complete Brownian macroscopic route on concrete large-dimension scales.
The constants depend only on the fixed positive variance interval. No access,
restart, independence, or route probability is an added hypothesis. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

def brownianRouteVarianceCap (σhi : ℝ) : ℝ := max 1 σhi
def brownianRouteDensityRange (σlo σhi : ℝ) : ℝ := 36 * brownianRouteVarianceCap σhi / σlo
def brownianRoutePushFactor (σlo σhi : ℝ) : ℝ :=
  13 * brownianRemoteFactor ((gaussianBoxDensityFloor (brownianRouteDensityRange σlo σhi)) ^ 3 / 131072) + 4
def brownianRouteConfinementParameter (σhi : ℝ) : ℕ := max 1 ⌈16 * σhi ^ 2⌉₊
def brownianRouteCost (σlo σhi : ℝ) : ℝ :=
  brownianAccessCost (gaussianBoxDensityFloor ((brownianRoutePushFactor σlo σhi + 1) / σlo)) (5 * σhi) +
  brownianAccessCost (gaussianBoxDensityFloor (brownianRouteDensityRange σlo σhi)) 16 +
  200 * (brownianRouteConfinementParameter σhi : ℝ) * Real.log 16

set_option maxHeartbeats 800000 in
theorem euclidean_brownian_macroscopic_route_lower
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 3000000 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) (hVm : ∀ t, Measurable (V t))
    {σlo σhi σ r R : ℝ} (hσlo : 0 < σlo) (hloσ : σlo ≤ σ) (hσhi : σ ≤ σhi)
    (hAdim : brownianRoutePushFactor σlo σhi + 2 ≤ (d : ℝ))
    (hr : brownianRouteVarianceCap σhi ≤ r) (hrR : r * (d : ℝ) ≤ R)
    (start center : EuclideanSpace ℝ (Fin d)) (hcenter : ‖center‖ ≤ R)
    (hstart : ‖center - start‖ ≤ 2 * r) (H : ℕ) (hH : (H : ℝ) ≤ 2 * R ^ 2) :
    Real.exp (-brownianRouteCost σlo σhi * (d : ℝ) ^ 2) ≤
      P.real {ω | (∀ n : ℕ, 30 * r ^ 2 ≤ (n : ℝ) → n ≤ H →
          12 * r < dist (start + σ • V n ω) center) ∧
        (∀ n : ℕ, R ^ 2 / 2 ≤ (n : ℝ) → n ≤ H → ‖start + σ • V n ω‖ ≤ R / 2)} := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let Q := brownianRouteVarianceCap σhi
  let M := brownianRouteDensityRange σlo σhi
  let A := brownianRoutePushFactor σlo σhi
  let m := brownianRouteConfinementParameter σhi
  let i : Fin d := ⟨0, by omega⟩
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (A * r)
  let target : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single i (if 0 ≤ center i then -(R / 4) else R / 4)
  let n₀ : ℕ := ⌈20 * r ^ 2⌉₊
  let N : ℕ := ⌊(R / (8 * Q)) ^ 2⌋₊
  let w := R / (128 * Real.sqrt (d : ℝ))
  have hσ : 0 < σ := hσlo.trans_le hloσ
  have hhi : 0 < σhi := hσ.trans_le hσhi
  have hQ : 1 ≤ Q := le_max_left _ _
  have hhiQ : σhi ≤ Q := le_max_right _ _
  have hQr : Q ≤ r := hr
  have hr1 : 1 ≤ r := hQ.trans hQr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hdR : (3000000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hR : 0 < R := (mul_pos hr0 hd0).trans_le hrR
  have hRQ : 16 * Q ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hdR hr0.le]
  have hA0 : 0 ≤ A := by dsimp [A, brownianRoutePushFactor, brownianRemoteFactor]; positivity
  have hM : 0 ≤ M := by dsimp [M, brownianRouteDensityRange, Q, brownianRouteVarianceCap]; positivity
  have hvnorm : ‖v‖ = A * r := by
    simp [v, Real.norm_eq_abs, abs_of_nonneg hA0, abs_of_pos hr0]
  have hvcoord : v i = A * r := by simp [v]
  have htargetnorm : ‖target‖ = R / 4 := by
    dsimp [target]
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos hR]
  have htargetfar : R / 4 ≤ |(target - center) i| := by
    change R / 4 ≤ |target i - center i|
    have htc : target i = if 0 ≤ center i then -(R / 4) else R / 4 := by simp [target]
    rw [htc]
    split_ifs with hc
    · exact (by linarith : R / 4 ≤ -(-(R / 4) - center i)).trans (neg_le_abs _)
    · exact (by linarith : R / 4 ≤ R / 4 - center i).trans (le_abs_self _)
  have hremote : brownianRemoteFactor ((gaussianBoxDensityFloor M) ^ 3 / 131072) * (13 * r) ≤
      |(center - (start + v)) i| := by
    have hc := (PiLp.norm_apply_le (center - start) i).trans hstart
    change |center i - start i| ≤ 2 * r at hc
    change _ ≤ |center i - (start i + v i)|
    rw [hvcoord]
    apply le_trans _ (neg_le_abs _)
    have hc' := (abs_le.mp hc).2
    dsimp only [A, brownianRoutePushFactor]
    change _ ≤ -(center i - (start i + (13 * brownianRemoteFactor
      ((gaussianBoxDensityFloor M) ^ 3 / 131072) + 4) * r))
    nlinarith
  have hnominal : ‖start + v‖ ≤ 2 * R := by
    have hs := norm_le_norm_sub_add start center
    rw [norm_sub_rev start center] at hs
    have hv := norm_add_le start v
    rw [hvnorm] at hv
    have hdim := mul_le_mul_of_nonneg_right hAdim hr0.le
    change (A + 2) * r ≤ (d : ℝ) * r at hdim
    nlinarith
  obtain ⟨hN, hNlo, hNhi, hNmax⟩ := brownian_route_access_time hQ hRQ
  obtain ⟨hw, hρw, hwsize, hsmall, hsepgeom, hinnergeom⟩ := brownian_route_box_scales hd hr0 hrR
  have hσtime : σ * Real.sqrt (N : ℝ) ≤ R / 8 := by
    have hσQ : σ ≤ Q := hσhi.trans hhiQ
    calc
      _ ≤ Q * (R / (8 * Q)) := mul_le_mul hσQ hNhi (Real.sqrt_nonneg _) (by linarith)
      _ = _ := by field_simp
  have hnear i' : |(target - (start + v)) i'| + w ≤ M * σ * Real.sqrt (N : ℝ) := by
    have hcoord := PiLp.norm_apply_le (target - (start + v)) i'
    change |(target - (start + v)) i'| ≤ ‖target - (start + v)‖ at hcoord
    have hnorm := norm_sub_le target (start + v)
    have hwR : w ≤ R / 128 := by
      apply div_le_div_of_nonneg_left hR.le (by norm_num)
      have hs : 1 ≤ Real.sqrt (d : ℝ) := (Real.le_sqrt (by norm_num) hd0.le).mpr (by nlinarith)
      nlinarith
    have hdiff : |(target - (start + v)) i'| + w ≤ 3 * R := by
      rw [htargetnorm] at hnorm
      linarith
    have htime := mul_le_mul hloσ hNlo (by positivity : 0 ≤ R / (12 * Q)) hσ.le
    have he : M * (σlo * (R / (12 * Q))) = 3 * R := by
      dsimp [M, brownianRouteDensityRange]
      change (36 * Q / σlo) * (σlo * (R / (12 * Q))) = 3 * R
      field_simp
      ring
    calc
      _ ≤ 3 * R := hdiff
      _ = M * (σlo * (R / (12 * Q))) := he.symm
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left htime hM
  have hwidth : σ * Real.sqrt (N : ℝ) ≤ 16 * w * Real.sqrt (d : ℝ) := by
    have he : 16 * w * Real.sqrt (d : ℝ) = R / 8 := by
      rw [mul_assoc, hwsize]
      ring
    rwa [he]
  have hm : 1 ≤ m := le_max_left _ _
  have hvariance : (4 * σ) ^ 2 ≤ (m : ℝ) := by
    have hmR : (⌈16 * σhi ^ (2 : ℕ)⌉₊ : ℝ) ≤ m := by
      dsimp only [m, brownianRouteConfinementParameter]
      exact_mod_cast (le_max_right 1 ⌈16 * σhi ^ (2 : ℕ)⌉₊)
    have hceil := Nat.le_ceil (16 * σhi ^ (2 : ℕ))
    nlinarith [pow_le_pow_left₀ hσ.le hσhi 2]
  have hn := brownian_route_initial_time hr1
  have hlo := euclidean_brownian_route_blocks_lower (by omega) hG hmean hcov hcont hVm
    start center target v hσlo hloσ hσhi hr0 hA0 hvnorm.le hn.1 hn.2 hM
    (by norm_num : (0 : ℝ) < 16) (by linarith : 4 * σ ≤ 13 * r) hw hρw
    (by positivity : 0 < R / 4) hremote htargetfar hsmall hN
    (by linarith : σ * Real.sqrt (N : ℝ) ≤ 4 * (R / 4)) hnear hwidth hm hvariance hR hH
  change Real.exp (-brownianRouteCost σlo σhi * (d : ℝ) ^ 2) ≤
    P.real (euclideanRouteBlocks V σ start center target v r (13 * r) w R n₀ N H) at hlo
  apply hlo.trans
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  intro ω hω
  have hfar : 13 * r + w * Real.sqrt (d : ℝ) + R / 8 < dist target center :=
    hsepgeom.trans_le (htargetfar.trans (PiLp.norm_apply_le (target - center) i))
  have hinner : ‖target‖ + r + w * Real.sqrt (d : ℝ) + R / 8 ≤ R / 2 := by
    rwa [htargetnorm]
  have hgeom := euclideanRouteBlocks_geometry hw.le (le_refl (13 * r)) hfar hinner hω
  have hdone := brownian_route_completion_time (by omega) hr1 hrR hQ hRQ
  constructor
  · intro n hn' hnH
    apply hgeom.1 n _ hnH
    have hn₀R : (n₀ : ℝ) ≤ n := by dsimp [n₀]; nlinarith [hn.2, sq_nonneg r]
    exact_mod_cast hn₀R
  · intro n hn' hnH
    apply hgeom.2 n _ hnH
    exact_mod_cast (hdone.trans hn')

end Capacity
