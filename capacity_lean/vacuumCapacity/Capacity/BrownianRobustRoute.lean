import Capacity.BrownianRoute
import Capacity.BrownianExpandingBall
import Capacity.BrownianConfinementAbsorption

/-! The assembled Brownian route with a growing late exclusion radius.
The late-return error is removed unconditionally from the actual route event. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

def brownianRouteDimension (σlo σhi : ℝ) : ℕ :=
  max 3000000 (max ⌈brownianRoutePushFactor σlo σhi + 2⌉₊
    (max ⌈brownianRouteVarianceCap σhi⌉₊ (max ⌈brownianRouteCost σlo σhi + 6⌉₊
      ⌈Real.log (2 * (24 / σlo) ^ (30 : ℕ))⌉₊)))

theorem brownianRouteCost_pos (σlo σhi : ℝ) : 0 < brownianRouteCost σlo σhi := by
  have hl : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  unfold brownianRouteCost brownianAccessCost
  positivity

def brownianRobustRoute {d : ℕ} {Ω : Type*} (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (start center : EuclideanSpace ℝ (Fin d)) (r R : ℝ) (H : ℕ) : Set Ω :=
  {ω | (∀ n : ℕ, 30 * r ^ 2 ≤ (n : ℝ) → n ≤ H →
      (if n ≤ ⌊r ^ (5 / 2 : ℝ)⌋₊ then 12 * r else 12 * (n : ℝ) ^ (2 / 5 : ℝ)) <
        dist (start + σ • V n ω) center) ∧
    (∀ n : ℕ, R ^ 2 / 2 ≤ (n : ℝ) → n ≤ H → ‖start + σ • V n ω‖ ≤ R / 2)}

theorem euclidean_brownian_robust_route_lower
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 3000000 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) (hVm : ∀ t, Measurable (V t))
    {σlo σhi σ r R : ℝ} (hσlo : 0 < σlo) (hloσ : σlo ≤ σ) (hσhi : σ ≤ σhi)
    (hAdim : brownianRoutePushFactor σlo σhi + 2 ≤ (d : ℝ))
    (hr : brownianRouteVarianceCap σhi ≤ r) (hrR : r * (d : ℝ) ≤ R)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ r)
    (hcoef : 2 * (24 / σlo) ^ 30 ≤ Real.exp (d : ℝ))
    (hcost : brownianRouteCost σlo σhi + 6 ≤ (d : ℝ))
    (start center : EuclideanSpace ℝ (Fin d)) (hcenter : ‖center‖ ≤ R)
    (hstart : ‖center - start‖ ≤ 2 * r) (H : ℕ) (hH : (H : ℝ) ≤ 2 * R ^ 2) :
    Real.exp (-brownianRouteCost σlo σhi * (d : ℝ) ^ 2) / 2 ≤
      P.real (brownianRobustRoute V σ start center r R H) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let E : Set Ω := {ω | (∀ n : ℕ, 30 * r ^ 2 ≤ (n : ℝ) → n ≤ H →
      12 * r < dist (start + σ • V n ω) center) ∧
    (∀ n : ℕ, R ^ 2 / 2 ≤ (n : ℝ) → n ≤ H → ‖start + σ • V n ω‖ ≤ R / 2)}
  let F : Set Ω := {ω | ∃ n : ℕ, ⌊r ^ (5 / 2 : ℝ)⌋₊ < n ∧ n ≤ H ∧
    ‖start + σ • V n ω - center‖ ≤ 12 * (n : ℝ) ^ (2 / 5 : ℝ)}
  have hE := euclidean_brownian_macroscopic_route_lower hd hG hmean hcov hcont hVm
    hσlo hloσ hσhi hAdim hr hrR start center hcenter hstart H hH
  have hF : P.real F ≤ Real.exp (-(d : ℝ) ^ 3) := by
    apply euclidean_brownian_expanding_ball_strong_scale (by omega) hG hmean hcov hcont
      start center hσlo hloσ (by norm_num : (0 : ℝ) ≤ 12) hscale _ H
    norm_num
    exact hcoef
  have herror := brownian_confinement_dominates_exit_error (by omega : 1 ≤ d) hcost
  have hsub : E \ F ⊆ brownianRobustRoute V σ start center r R H := by
    rintro ω ⟨hω, hf⟩
    refine ⟨?_, hω.2⟩
    intro n hn hnH
    split_ifs with hearly
    · exact hω.1 n hn hnH
    · rw [dist_eq_norm]
      exact lt_of_not_ge (fun hnear ↦ hf ⟨n, by omega, hnH, hnear⟩)
  calc
    _ ≤ P.real E - P.real F := by
      change Real.exp (-brownianRouteCost σlo σhi * (d : ℝ) ^ 2) ≤ P.real E at hE
      linarith [Real.exp_pos (-(d : ℝ) ^ 3)]
    _ ≤ P.real (E \ F) := le_measureReal_sdiff
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)

/-- The strong-scale route with every numerical threshold supplied by one
fixed dimension bound depending only on the variance interval. -/
theorem euclidean_brownian_robust_route_uniform
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {σlo σhi σ r R : ℝ} (hσlo : 0 < σlo) (hloσ : σlo ≤ σ) (hσhi : σ ≤ σhi)
    (hd : brownianRouteDimension σlo σhi ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) (hVm : ∀ t, Measurable (V t))
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ r) (hrR : r * (d : ℝ) ≤ R)
    (start center : EuclideanSpace ℝ (Fin d)) (hcenter : ‖center‖ ≤ R)
    (hstart : ‖center - start‖ ≤ 2 * r) (H : ℕ) (hH : (H : ℝ) ≤ 2 * R ^ 2) :
    Real.exp (-brownianRouteCost σlo σhi * (d : ℝ) ^ 2) / 2 ≤
      P.real (brownianRobustRoute V σ start center r R H) := by
  unfold brownianRouteDimension at hd
  have hdlarge : 3000000 ≤ d := by omega
  have hA : ⌈brownianRoutePushFactor σlo σhi + 2⌉₊ ≤ d := by omega
  have hQ : ⌈brownianRouteVarianceCap σhi⌉₊ ≤ d := by omega
  have hC : ⌈brownianRouteCost σlo σhi + 6⌉₊ ≤ d := by omega
  have hE : ⌈Real.log (2 * (24 / σlo) ^ (30 : ℕ))⌉₊ ≤ d := by omega
  have hAdim : brownianRoutePushFactor σlo σhi + 2 ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hA)
  have hcost : brownianRouteCost σlo σhi + 6 ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hC)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd5 : (d : ℝ) ≤ (d : ℝ) ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hd1 (show 1 ≤ 5 by decide)
  have hr : brownianRouteVarianceCap σhi ≤ r := by
    have hQd : brownianRouteVarianceCap σhi ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hQ)
    linarith [Real.add_one_le_exp ((d : ℝ) ^ 5)]
  have hcoef : 2 * (24 / σlo) ^ (30 : ℕ) ≤ Real.exp (d : ℝ) := by
    have hlog : Real.log (2 * (24 / σlo) ^ (30 : ℕ)) ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hE)
    have he := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by positivity : 0 < 2 * (24 / σlo) ^ (30 : ℕ))] at he
  exact euclidean_brownian_robust_route_lower hdlarge hG hmean hcov hcont hVm
    hσlo hloσ hσhi hAdim hr hrR hscale hcoef hcost start center hcenter hstart H hH

end Capacity
