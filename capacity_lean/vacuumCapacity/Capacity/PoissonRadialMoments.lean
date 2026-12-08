import Capacity.PoissonFirstJumpIsotropy
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Radial moment bounds for the original nearest-Poisson increment.
The exponential tail and its mean are derived from the count laws, rather
than supplied as moment hypotheses. The radius r0 is normalized by a
geometric volume identity; existence of such radii is proved below. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace Capacity

def normalizedRadialPower {d : ℕ} (r0 : ℝ) (y : Space d) : ℝ :=
  (‖y‖ / r0) ^ d

theorem measurable_normalizedRadialPower {d : ℕ} (r0 : ℝ) :
    Measurable (normalizedRadialPower (d := d) r0) := by
  unfold normalizedRadialPower
  fun_prop

theorem UnitPoissonCountLaw.normalizedRadialPower_tail {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {r0 : ℝ} (hr0 : 0 < r0) (hvol : volume (ball (0 : Space d) r0) = 1)
    {t : ℝ} (ht : 0 < t) :
    poissonFirstJumpLaw μ config {y | t ≤ normalizedRadialPower r0 y} =
      ENNReal.ofReal (Real.exp (-t)) := by
  let s := t ^ ((d : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hsd : s ^ d = t := Real.rpow_inv_natCast_pow ht.le hd.ne'
  have hevent : {y : Space d | t ≤ normalizedRadialPower r0 y} =
      (ball (0 : Space d) (s * r0))ᶜ := by
    ext y
    simp only [normalizedRadialPower, mem_ofPred_eq, mem_compl_iff,
      mem_ball, dist_zero_right, not_lt]
    rw [← Real.rpow_natCast, ← Real.rpow_inv_le_iff_of_pos ht.le
      (div_nonneg (norm_nonneg y) hr0.le) (by exact_mod_cast hd)]
    exact le_div_iff₀ hr0
  rw [hevent, hProcess.firstJumpLaw_tail hd,
    Measure.addHaar_ball_mul_of_pos volume _ hs,
    finrank_euclideanSpace, Fintype.card_fin, hsd, hvol, mul_one,
    ENNReal.toReal_ofReal ht.le]

/-- The normalized d-th radial power has mean one, proved by integrating
its exact exponential tail. -/
theorem UnitPoissonCountLaw.lintegral_normalizedRadialPower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {r0 : ℝ} (hr0 : 0 < r0) (hvol : volume (ball (0 : Space d) r0) = 1) :
    ∫⁻ y, ENNReal.ofReal (normalizedRadialPower r0 y) ∂poissonFirstJumpLaw μ config = 1 := by
  rw [lintegral_eq_lintegral_meas_le _
    (Filter.Eventually.of_forall (fun y => by
      exact pow_nonneg (div_nonneg (norm_nonneg y) hr0.le) d))
    (measurable_normalizedRadialPower r0).aemeasurable]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact hProcess.normalizedRadialPower_tail hd hr0 hvol ht
    _ = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (Filter.Eventually.of_forall (fun t => (Real.exp_pos (-t)).le)),
        integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

theorem UnitPoissonCountLaw.integrable_normalizedRadialPower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {r0 : ℝ} (hr0 : 0 < r0) (hvol : volume (ball (0 : Space d) r0) = 1) :
    Integrable (normalizedRadialPower r0) (poissonFirstJumpLaw μ config) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_normalizedRadialPower r0).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y =>
      pow_nonneg (div_nonneg (norm_nonneg y) hr0.le) d))).mp
  rw [hProcess.lintegral_normalizedRadialPower hd hr0 hvol]
  exact ENNReal.one_ne_top

theorem UnitPoissonCountLaw.integral_normalizedRadialPower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {r0 : ℝ} (hr0 : 0 < r0) (hvol : volume (ball (0 : Space d) r0) = 1) :
    ∫ y, normalizedRadialPower r0 y ∂poissonFirstJumpLaw μ config = 1 := by
  have hnn : 0 ≤ᵐ[poissonFirstJumpLaw μ config] normalizedRadialPower r0 :=
    Filter.Eventually.of_forall (fun y => pow_nonneg (div_nonneg (norm_nonneg y) hr0.le) d)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (measurable_normalizedRadialPower r0).aestronglyMeasurable,
    hProcess.lintegral_normalizedRadialPower hd hr0 hvol, ENNReal.toReal_one]

theorem norm_pow_le_normalizedRadialPower {d q : ℕ} {r0 : ℝ}
    (hr0 : 0 < r0) (hq : q ≤ d) (y : Space d) :
    ‖y‖ ^ q ≤ r0 ^ q * (1 + normalizedRadialPower r0 y) := by
  have hx : 0 ≤ ‖y‖ / r0 := div_nonneg (norm_nonneg y) hr0.le
  have hpow : (‖y‖ / r0) ^ q ≤ 1 + (‖y‖ / r0) ^ d := by
    by_cases hle : ‖y‖ / r0 ≤ 1
    · exact (pow_le_one₀ hx hle).trans (by linarith [pow_nonneg hx d])
    · exact (pow_le_pow_right₀ (le_of_not_ge hle) hq).trans (by linarith)
  have := mul_le_mul_of_nonneg_left hpow (pow_nonneg hr0.le q)
  simpa only [normalizedRadialPower, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hr0.ne'),
    mul_comm (r0 ^ q)] using this

/-- All powers through dimension d are integrable under the original
first-jump law. In particular, d>=4 supplies the first four moments. -/
theorem UnitPoissonCountLaw.integrable_firstJump_norm_pow {d q : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {r0 : ℝ} (hr0 : 0 < r0) (hvol : volume (ball (0 : Space d) r0) = 1)
    (hq : q ≤ d) : Integrable (fun y : Space d => ‖y‖ ^ q) (poissonFirstJumpLaw μ config) := by
  have := hProcess.firstJumpLaw_probability
  have hmajor := ((integrable_const (1 : ℝ)).add
    (hProcess.integrable_normalizedRadialPower hd hr0 hvol)).const_mul (r0 ^ q)
  apply hmajor.mono' (by fun_prop)
  exact Filter.Eventually.of_forall (fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg y) q)]
    exact norm_pow_le_normalizedRadialPower hr0 hq y)

theorem UnitPoissonCountLaw.firstJump_norm_moment_upper {d q : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {r0 : ℝ} (hr0 : 0 < r0) (hvol : volume (ball (0 : Space d) r0) = 1)
    (hq : q ≤ d) :
    ∫ y : Space d, ‖y‖ ^ q ∂poissonFirstJumpLaw μ config ≤ 2 * r0 ^ q := by
  have := hProcess.firstJumpLaw_probability
  have hn := hProcess.integrable_normalizedRadialPower hd hr0 hvol
  calc
    _ ≤ ∫ y, r0 ^ q * (1 + normalizedRadialPower r0 y) ∂poissonFirstJumpLaw μ config :=
      integral_mono (hProcess.integrable_firstJump_norm_pow hd hr0 hvol hq)
        (((integrable_const (1 : ℝ)).add hn).const_mul _) (norm_pow_le_normalizedRadialPower hr0 hq)
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_const _) hn,
        integral_const, probReal_univ, one_smul,
        hProcess.integral_normalizedRadialPower hd hr0 hvol]
      ring

theorem UnitPoissonCountLaw.firstJump_norm_moment_lower {d q : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {r0 : ℝ} (hr0 : 0 < r0) (hvol : volume (ball (0 : Space d) r0) = 1)
    (hq : q ≤ d) :
    Real.exp (-1) * r0 ^ q ≤ ∫ y : Space d, ‖y‖ ^ q ∂poissonFirstJumpLaw μ config := by
  have := hProcess.firstJumpLaw_probability
  let E := (ball (0 : Space d) r0)ᶜ
  have hE : MeasurableSet E := isOpen_ball.measurableSet.compl
  have hmass : (poissonFirstJumpLaw μ config).real E = Real.exp (-1) := by
    rw [Measure.real, hProcess.firstJumpLaw_tail hd, hvol, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  calc
    _ = ∫ y, E.indicator (fun _ : Space d => r0 ^ q) y ∂poissonFirstJumpLaw μ config := by
      rw [integral_indicator_const _ hE, hmass, smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono ((integrable_const _).indicator hE)
        (hProcess.integrable_firstJump_norm_pow hd hr0 hvol hq)
      intro y
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy]
        exact pow_le_pow_left₀ hr0.le (by
          simpa only [E, mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hy) q
      · rw [indicator_of_notMem hy]
        exact pow_nonneg (norm_nonneg y) q

/-- The normalizing radius is available geometrically, so using it adds
no probabilistic or model hypothesis. -/
theorem exists_ball_radius_of_volume {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 < M) :
    ∃ r : ℝ, 0 < r ∧ volume (ball (0 : Space d) r) = ENNReal.ofReal M := by
  let v := (volume (ball (0 : Space d) 1)).toReal
  have hv : 0 < v := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Space d) zero_lt_one).ne' measure_ball_lt_top.ne
  let r := (M / v) ^ ((d : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hM hv) _
  refine ⟨r, hr, ?_⟩
  rw [Measure.addHaar_ball_of_pos volume _ hr, finrank_euclideanSpace,
    Fintype.card_fin, Real.rpow_inv_natCast_pow (div_pos hM hv).le hd.ne']
  have hvvol : volume (ball (0 : Space d) 1) = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rw [hvvol]
  rw [← ENNReal.ofReal_mul (div_pos hM hv).le]
  congr 1
  exact div_mul_cancel₀ M hv.ne'

end Capacity
