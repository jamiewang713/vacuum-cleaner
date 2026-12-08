import Paper62.RouteFluctuations
import Capacity.BrownianCubeBounds
import Mathlib.Analysis.PSeries

/-! The late expanding-ball error for the large-radius route on page 15.
Time j is elapsed time after a deterministic cut q. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal Topology
namespace Capacity.Paper62

private theorem large_route_ball_at {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) (v x : Space d)
    {q j : ℕ} (hj : 0 < j) (hq : q ≤ j) {σ : ℝ} (hσ : 0.1 ≤ σ) :
    P.real {w | ‖v+σ • B j w-x‖ ≤ 3*((q+j:ℕ):ℝ)^(2/5:ℝ)} ≤
      (120*(j:ℝ)^(-(1/10):ℝ))^d := by
  let := hB.gaussian.isProbabilityMeasure
  have jp : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have sp : 0 < σ := by linarith
  let z := σ⁻¹ • (x-v)
  let r := 6*(j:ℝ)^(2/5:ℝ)/σ
  have size : ((q+j:ℕ):ℝ)^(2/5:ℝ) ≤ 2*(j:ℝ)^(2/5:ℝ) := by
    have hi : ((q+j:ℕ):ℝ) ≤ 2*j := by push_cast; linarith [Nat.cast_le (α := ℝ).mpr hq]
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hi (by norm_num : (0:ℝ) ≤ 2/5)).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) jp.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (2/5:ℝ) ≤ 1)
  have sub : {w | ‖v+σ • B j w-x‖ ≤ 3*((q+j:ℕ):ℝ)^(2/5:ℝ)} ⊆
      {w | (fun i => B j w i) ∈ coordinateCube (fun i => z i) r} := by
    intro w hw i
    have eq : v+σ • B j w-x = σ • (B j w-z) := by
      dsimp [z]; rw [smul_sub,smul_smul,mul_inv_cancel₀ sp.ne',one_smul]; module
    change ‖v+σ • B j w-x‖ ≤ _ at hw
    rw [eq,norm_smul,Real.norm_of_nonneg sp.le] at hw
    apply (PiLp.norm_apply_le (B j w-z) i).trans
    apply (le_div_iff₀ sp).mpr
    linarith
  have box := brownian_cube_endpoint_upper (brownian_family_of_euclidean hB.gaussian hB.mean hB.covariance hB.continuous_paths)
    (t := (j:ℕ)) (by exact_mod_cast hj) (fun i => z i) (show 0 ≤ r by dsimp [r]; positivity)
  apply ((measureReal_mono (μ := P) sub).trans box).trans (pow_le_pow_left₀ (by dsimp [r]; positivity) ?_ d)
  change 2*(6*(j:ℝ)^(2/5:ℝ)/σ)/Real.sqrt j ≤ _
  rw [Real.sqrt_eq_rpow]
  calc
    _ = (12/σ)*((j:ℝ)^(2/5:ℝ)/(j:ℝ)^(1/2:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_sub jp,show (2/5:ℝ)-1/2 = -(1/10) by norm_num]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ sp).mpr (by linarith)) (by positivity)

/-- After a deterministic cut, the error for integer visits with radius
three times the absolute time to the power 2/5 is exponentially small in
d log s. The estimate is uniform over the starting offset and horizon. -/
theorem large_route_expanding_return {h : ℝ} (hh : 0 < h) : ∀ᶠ d : ℕ in atTop,
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d},
    StandardBrownianMotion B P → ∀ (v x : Space d) {σ s : ℝ}, 0.1 ≤ σ → Real.exp (h*d) ≤ s →
    ∀ q S : ℕ, P.real {w | ∃ j : ℕ, s ≤ j ∧ q ≤ j ∧ j ≤ S ∧ ‖v+σ • B j w-x‖ ≤ 3*((q+j:ℕ):ℝ)^(2/5:ℝ)} ≤
      Real.exp (-(d:ℝ)*Real.log s/80) := by
  let K := ∑' j : ℕ, ((j:ℝ)^2)⁻¹
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hh
  filter_upwards [grow.eventually_ge_atTop (max (20*Real.log 120) (80*K+1)),eventually_ge_atTop 80] with d large hd
  intro Ω _ P B hB v x σ s hσ hs q S
  let := hB.gaussian.isProbabilityMeasure
  have dr : (80:ℝ) ≤ d := by exact_mod_cast hd
  have sp := (Real.exp_pos _).trans_le hs
  have sl := (Real.le_log_iff_exp_le sp).mpr hs
  have sk := (le_max_right ..).trans (large.trans sl)
  have s₁ : 1 ≤ s := (Real.one_le_exp (mul_nonneg hh.le (Nat.cast_nonneg _))).trans hs
  let I := (Finset.range (S+1)).filter fun j : ℕ => s ≤ (j:ℝ) ∧ q ≤ j
  let E (j : ℕ) := {w | ‖v+σ • B j w-x‖ ≤ 3*((q+j:ℕ):ℝ)^(2/5:ℝ)}
  have each (j : ℕ) (hj : j ∈ I) :
      P.real (E j) ≤ Real.exp (-(d:ℝ)*Real.log s/40)*((j:ℝ)^2)⁻¹ := by
    obtain ⟨lo,ql⟩ := (Finset.mem_filter.mp hj).2
    have jp := sp.trans_le lo
    have lj := Real.log_le_log sp lo
    have small := (le_max_left ..).trans (large.trans (sl.trans lj))
    apply (large_route_ball_at hB v x (Nat.cast_pos.mp jp) ql hσ).trans
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_rpow jp,
      Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_inv,Real.log_pow]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left lj (Nat.cast_nonneg d),mul_le_mul_of_nonneg_right dr (Real.log_nonneg (s₁.trans lo))]
  have sub : {w | ∃ j : ℕ, s ≤ j ∧ q ≤ j ∧ j ≤ S ∧ ‖v+σ • B j w-x‖ ≤ 3*((q+j:ℕ):ℝ)^(2/5:ℝ)} ⊆ ⋃ j ∈ I, E j := by
    rintro w ⟨j,lo,ql,hi,hit⟩
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),lo,ql⟩,hit⟩
  apply ((measureReal_mono (μ := P) sub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le I E).trans (Finset.sum_le_sum each))).trans
  rw [← Finset.mul_sum]
  have series := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).sum_le_tsum I (fun _ _ => by positivity)
  have absorb : K ≤ Real.exp ((d:ℝ)*Real.log s/80) := by
    nlinarith only [sk,Real.add_one_le_exp ((d:ℝ)*Real.log s/80),mul_le_mul_of_nonneg_right dr (Real.log_nonneg s₁),Real.log_nonneg s₁]
  calc
    _ ≤ Real.exp (-(d:ℝ)*Real.log s/40)*Real.exp ((d:ℝ)*Real.log s/80) :=
      mul_le_mul_of_nonneg_left (series.trans absorb) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Capacity.Paper62
