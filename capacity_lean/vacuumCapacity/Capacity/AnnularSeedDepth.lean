import Capacity.AnnularSeed
import Capacity.NormalizedBallRadii
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial depth and obstacle clearance of the original-model initial
block. The variance bounds follow from normalized-ball cube comparisons. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal Topology

namespace Capacity

def initialBlockDepth (d : ℕ) (variance : ℝ) : ℝ :=
  Real.sqrt (((d ^ 12 - 1 : ℕ) : ℝ) * variance / 8)

theorem UnitPoissonCountLaw.directional_variance_dimension_bounds
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 2 ≤ d) {e : Space d} (he : ‖e‖ = 1) :
    Real.exp (-1) / (4 * (d : ℝ)) ≤ poissonDirectionalMoment μ config e 2 ∧
      poissonDirectionalMoment μ config e 2 ≤ 1 / 2 := by
  obtain ⟨r0, hr0, hv⟩ := exists_ball_radius_of_volume (by omega : 0 < d) (M := 1) zero_lt_one
  rw [ENNReal.ofReal_one] at hv
  have hlo := normalized_ball_radius_lower (by omega) hr0 hv
  have hhi := normalized_ball_radius_upper (by omega) hr0 hv
  have hml := hProcess.firstJump_norm_moment_lower (by omega) hr0 hv hd
  have hmu := hProcess.firstJump_norm_moment_upper (by omega) hr0 hv hd
  rw [← hProcess.firstJump_directional_second_moment hd he] at hml hmu
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hrlo : (1 / 4 : ℝ) ≤ r0 ^ 2 := by nlinarith
  have hrhi : r0 ^ 2 ≤ (d : ℝ) / 4 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hrlo (Real.exp_pos (-1)).le
    nlinarith
  · have hh : (d : ℝ) * (poissonDirectionalMoment μ config e 2 - 1 / 2) ≤ 0 := by
      nlinarith
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh hdR)

theorem UnitPoissonCountLaw.initialBlockDepth_sq_bounds
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 4 ≤ d) {e : Space d} (he : ‖e‖ = 1) :
    Real.exp (-1) * (d : ℝ) ^ 11 / 64 ≤
        initialBlockDepth d (poissonDirectionalMoment μ config e 2) ^ 2 ∧
      initialBlockDepth d (poissonDirectionalMoment μ config e 2) ^ 2 ≤ (d : ℝ) ^ 12 / 16 := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdim : 0 < (d : ℝ) := by linarith
  have hpow : 2 ≤ d ^ 12 := (show 2 ≤ d by omega).trans
    (le_self_pow (show 1 ≤ d by omega) (show 12 ≠ 0 by norm_num))
  have hnR : ((d ^ 12 - 1 : ℕ) : ℝ) = (d : ℝ) ^ 12 - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hpowR : (2 : ℝ) ≤ (d : ℝ) ^ 12 := by exact_mod_cast hpow
  obtain ⟨hl, hu⟩ := hProcess.directional_variance_dimension_bounds (by omega) he
  have hA := (hProcess.firstJump_directional_second_pos (by omega) he).le
  rw [initialBlockDepth, Real.sq_sqrt (by positivity), hnR]
  constructor
  · calc
      _ = ((d : ℝ) ^ 12 / 16) * (Real.exp (-1) / (4 * (d : ℝ))) := by
        field_simp
        ring
      _ ≤ ((d : ℝ) ^ 12 / 16) * poissonDirectionalMoment μ config e 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hpowR) hA]
  · have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ (d : ℝ) ^ 12 - 1 by linarith)
    nlinarith

/-- The manuscript's h between c*d^(11/2) and d^6/4, expressed using
integer powers and sqrt(d). The numerical constant is sqrt(exp(-1))/8. -/
theorem UnitPoissonCountLaw.initialBlockDepth_bounds
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 4 ≤ d) {e : Space d} (he : ‖e‖ = 1) :
    Real.sqrt (Real.exp (-1)) / 8 * (d : ℝ) ^ 5 * Real.sqrt d ≤
        initialBlockDepth d (poissonDirectionalMoment μ config e 2) ∧
      initialBlockDepth d (poissonDirectionalMoment μ config e 2) ≤ (d : ℝ) ^ 6 / 4 := by
  obtain ⟨hl, hu⟩ := hProcess.initialBlockDepth_sq_bounds hd he
  have h0 : 0 ≤ initialBlockDepth d (poissonDirectionalMoment μ config e 2) := Real.sqrt_nonneg _
  have hleftsq : (Real.sqrt (Real.exp (-1)) / 8 * (d : ℝ) ^ 5 * Real.sqrt d) ^ 2 =
      Real.exp (-1) * (d : ℝ) ^ 11 / 64 := by
    calc
      _ = Real.sqrt (Real.exp (-1)) ^ 2 * (d : ℝ) ^ 10 * Real.sqrt d ^ 2 / 64 := by ring
      _ = _ := by rw [Real.sq_sqrt (Real.exp_pos _).le, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  have hrightsq : ((d : ℝ) ^ 6 / 4) ^ 2 = (d : ℝ) ^ 12 / 16 := by ring
  have hleft : 0 ≤ Real.sqrt (Real.exp (-1)) / 8 * (d : ℝ) ^ 5 * Real.sqrt d := by positivity
  have hright : 0 ≤ (d : ℝ) ^ 6 / 4 := by positivity
  constructor <;> nlinarith

/-- For every fixed shell width K*sqrt(d), the seed's depth clears five
times that width above a dimension threshold uniform in the original law. -/
theorem initialBlockDepth_eventually_clears_shell (K : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (config : Ω → Configuration d), UnitPoissonCountLaw μ config →
      ∀ e : Space d, ‖e‖ = 1 →
        K * Real.sqrt d < initialBlockDepth d (poissonDirectionalMoment μ config e 2) / 5 := by
  have ht : Tendsto (fun d : ℕ => (d : ℝ) ^ 5) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (40 * K / Real.sqrt (Real.exp (-1))),
    eventually_ge_atTop 4] with d hd hd4 Ω _ μ config hProcess e he
  have hs : 0 < Real.sqrt (Real.exp (-1)) := Real.sqrt_pos.mpr (Real.exp_pos _)
  have hdim : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hc := (div_lt_iff₀ hs).mp hd
  have hm := mul_lt_mul_of_pos_right hc hdim
  have hl := (hProcess.initialBlockDepth_bounds hd4 he).1
  nlinarith

theorem initialBlock_time_eventually_before_entrance :
    ∀ᶠ d : ℕ in atTop, ∀ L : ℝ, Real.exp ((d : ℝ) / 2) ≤ L →
      (d : ℝ) ^ 6 / 4 < L / d ∧ d ^ 12 < ⌈(L / d) ^ 2⌉₊ := by
  have ht : Tendsto (fun d : ℕ => Real.exp ((d : ℝ) / 2) / (d : ℝ) ^ 7)
      atTop atTop := by
    convert (tendsto_exp_mul_div_rpow_atTop 7 (1 / 2) (by norm_num)).comp
      tendsto_natCast_atTop_atTop using 1
    funext d
    simp [div_eq_mul_inv, mul_comm]
  filter_upwards [ht.eventually_ge_atTop 2, eventually_ge_atTop 1] with d hd hd1 L hL
  have hdim : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 7)).mp hd
  have hq : 2 * (d : ℝ) ^ 6 ≤ L / d := by
    apply (le_div_iff₀ hdim).mpr
    calc
      _ = 2 * (d : ℝ) ^ 7 := by ring
      _ ≤ _ := hh.trans hL
  have hpow : 0 < (d : ℝ) ^ 6 := by positivity
  constructor
  · linarith
  · apply Nat.lt_ceil.mpr
    push_cast
    have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) ^ 6) hq 2
    nlinarith [sq_pos_of_pos hpow]

/-- Even the smallest permitted next logarithmic scale has enough time
for a fresh block: the old d^12 steps occupy at most one quarter. -/
theorem initialBlockDepth_eventually_next_duration :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (config : Ω → Configuration d), UnitPoissonCountLaw μ config →
      ∀ e : Space d, ‖e‖ = 1 →
        4 * (d : ℝ) ^ 12 ≤ (initialBlockDepth d (poissonDirectionalMoment μ config e 2)) ^ (11 / 5 : ℝ) := by
  let c : ℝ := Real.sqrt (Real.exp (-1)) / 8
  have hc : 0 < c := by dsimp [c]; positivity
  have hcp : 0 < c ^ (11 / 5 : ℝ) := Real.rpow_pos_of_pos hc _
  have ht : Tendsto (fun d : ℕ => (d : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (4 / c ^ (11 / 5 : ℝ)),
    eventually_ge_atTop 4] with d hd hd4 Ω _ μ config hProcess e he
  have hdim : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpowid : (d : ℝ) ^ 5 * Real.sqrt d = (d : ℝ) ^ (11 / 2 : ℝ) := by
    rw [show (11 / 2 : ℝ) = (5 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hdim,
      ← Real.sqrt_eq_rpow]
    norm_num
  have hl := (hProcess.initialBlockDepth_bounds hd4 he).1
  have hl' : c * (d : ℝ) ^ (11 / 2 : ℝ) ≤
      initialBlockDepth d (poissonDirectionalMoment μ config e 2) := by
    rw [← hpowid, ← mul_assoc]
    exact hl
  have hm := Real.rpow_le_rpow (by positivity : 0 ≤ c * (d : ℝ) ^ (11 / 2 : ℝ))
    hl' (by norm_num : (0 : ℝ) ≤ 11 / 5)
  have hfactor := (div_le_iff₀ hcp).mp hd
  calc
    _ ≤ (c ^ (11 / 5 : ℝ) * (d : ℝ) ^ (1 / 10 : ℝ)) * (d : ℝ) ^ 12 := by
      gcongr
      simpa only [mul_comm] using hfactor
    _ = (c * (d : ℝ) ^ (11 / 2 : ℝ)) ^ (11 / 5 : ℝ) := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hdim.le _), ← Real.rpow_mul hdim.le,
        show (11 / 2 : ℝ) * (11 / 5 : ℝ) = (1 / 10 : ℝ) + 12 by norm_num,
        Real.rpow_add hdim]
      norm_num
      ring
    _ ≤ _ := hm

/-- The polynomial initial success probability meets the numerical
bootstrap used in unconditional error absorption: p0 >= h^(-3). -/
theorem initialBlockDepth_eventually_probability_budget :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (config : Ω → Configuration d), UnitPoissonCountLaw μ config →
      ∀ e : Space d, ‖e‖ = 1 →
        (initialBlockDepth d (poissonDirectionalMoment μ config e 2)) ^ (-3 : ℝ) ≤
          1 / (10000 * (d : ℝ) ^ 12) := by
  let c : ℝ := Real.sqrt (Real.exp (-1)) / 8
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : Tendsto (fun d : ℕ => (d : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (10000 / c ^ 3),
    eventually_ge_atTop 4] with d hd hd4 Ω _ μ config hProcess e he
  have hdim : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
  have hl := (hProcess.initialBlockDepth_bounds hd4 he).1
  have hbase : c * (d : ℝ) ^ 5 ≤ initialBlockDepth d (poissonDirectionalMoment μ config e 2) := by
    exact (le_mul_of_one_le_right (by positivity) hs).trans hl
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ c * (d : ℝ) ^ 5) hbase 3
  have hfactor := (div_le_iff₀ (pow_pos hc 3)).mp hd
  have hden : 10000 * (d : ℝ) ^ 12 ≤
      initialBlockDepth d (poissonDirectionalMoment μ config e 2) ^ 3 := by
    calc
      _ ≤ ((d : ℝ) ^ 3 * c ^ 3) * (d : ℝ) ^ 12 := by gcongr
      _ = (c * (d : ℝ) ^ 5) ^ 3 := by ring
      _ ≤ _ := hcube
  have h0 : 0 ≤ initialBlockDepth d (poissonDirectionalMoment μ config e 2) := Real.sqrt_nonneg _
  rw [Real.rpow_neg h0, Real.rpow_ofNat, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hden

end Capacity
