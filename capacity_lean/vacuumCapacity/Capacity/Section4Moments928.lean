import Capacity.Section4Variance928
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! A layer-cake fourth-moment consequence of a stretched-exponential tail. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Capacity.Draft928

/-- Quantitative layer-cake bound before evaluating the gamma integral. -/
theorem power_lintegral_le_of_stretched_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : AEMeasurable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) {A b p q : ℝ}
    (hA : 0 ≤ A) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (htail : ∀ t : ℝ, 0 < t → μ {ω | t < f ω} ≤
      ENNReal.ofReal (A * Real.exp (-b * t ^ p))) :
    (∫⁻ ω, ENNReal.ofReal (f ω ^ q) ∂μ) ≤
      ENNReal.ofReal q *
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (A * (t ^ (q - 1) * Real.exp (-b * t ^ p))) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hf0 hf hq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  calc
    μ {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal (A * Real.exp (-b * t ^ p)) *
          ENNReal.ofReal (t ^ (q - 1)) :=
      mul_le_mul_of_nonneg_right (htail t ht0) (by positivity)
    _ = ENNReal.ofReal (A * (t ^ (q - 1) * Real.exp (-b * t ^ p))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem power_lintegral_finite_of_stretched_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : AEMeasurable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) {A b p q : ℝ} (hA : 0 ≤ A)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (htail : ∀ t : ℝ, 0 < t → μ {ω | t < f ω} ≤
      ENNReal.ofReal (A * Real.exp (-b * t ^ p))) :
    (∫⁻ ω, ENNReal.ofReal (f ω ^ q) ∂μ) < ⊤ := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hf0 hf hq]
  have hGamma : IntegrableOn
      (fun t : ℝ => t ^ (q - 1) * Real.exp (-b * t ^ p)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hp hb
  have hInt : IntegrableOn
      (fun t : ℝ => A * (t ^ (q - 1) * Real.exp (-b * t ^ p))) (Ioi 0) :=
    hGamma.const_mul A
  have hbound :
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (A * (t ^ (q - 1) * Real.exp (-b * t ^ p)))) < ⊤ := by
    convert hInt.lintegral_lt_top using 1
  have hmono :
      (∫⁻ t in Ioi (0 : ℝ), μ {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1))) ≤
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (A * (t ^ (q - 1) * Real.exp (-b * t ^ p))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    calc
      μ {ω | t < f ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
          ENNReal.ofReal (A * Real.exp (-b * t ^ p)) *
            ENNReal.ofReal (t ^ (q - 1)) :=
        mul_le_mul_of_nonneg_right (htail t ht0) (by positivity)
      _ = ENNReal.ofReal (A * (t ^ (q - 1) * Real.exp (-b * t ^ p))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  exact ENNReal.mul_lt_top (by finiteness) (lt_of_le_of_lt hmono hbound)

theorem fourth_lintegral_finite_of_stretched_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : AEMeasurable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) {A b p : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hp : 0 < p)
    (htail : ∀ t : ℝ, 0 < t → μ {ω | t < f ω} ≤
      ENNReal.ofReal (A * Real.exp (-b * t ^ p))) :
    (∫⁻ ω, ENNReal.ofReal (f ω ^ (4 : ℝ)) ∂μ) < ⊤ := by
  exact power_lintegral_finite_of_stretched_tail μ f hf hf0 hA hb hp
    (by norm_num) htail

/-- A uniform envelope for the `2^N` Poisson exploration tail after
normalizing a displacement by a constant times `N²`. -/
theorem uniform_poisson_tail_envelope
    (d N : ℕ) (hd : 0 < d) (hN : 0 < N)
    {c t : ℝ} (hc : 2 ≤ c) (ht : 0 < t) :
    min 1 (ENNReal.ofReal ((2 : ℝ) ^ N *
      Real.exp (-c * (N : ℝ) ^ d * t ^ d))) ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-(t ^ d))) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpow : (N : ℝ) ≤ (N : ℝ) ^ d :=
    le_self_pow₀ hN1 (Nat.ne_of_gt hd)
  have hlog : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).2 (by
      nlinarith [Real.add_one_le_exp (1 : ℝ)])
  rcases le_total t 1 with ht1 | ht1
  · have htpow : t ^ d ≤ 1 := by
      simpa using pow_le_pow_left₀ ht.le ht1 d
    have hr : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-(t ^ d)) := by
      rw [← Real.exp_add]
      simpa only [Real.exp_zero] using
        (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 + -(t ^ d) by linarith))
    exact (min_le_left _ _).trans (by simpa using ENNReal.ofReal_le_ofReal hr)
  · have htpow : 1 ≤ t ^ d := by
      simpa using (one_le_pow₀ ht1)
    have hcoef : (2 : ℝ) * N ≤ c * (N : ℝ) ^ d := by
      calc
        (2 : ℝ) * N ≤ 2 * (N : ℝ) ^ d := by gcongr
        _ ≤ c * (N : ℝ) ^ d := by gcongr
    have hbig : (2 : ℝ) * N * t ^ d ≤ c * (N : ℝ) ^ d * t ^ d := by
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hNt : t ^ d ≤ (N : ℝ) * t ^ d := by nlinarith
    have hNN : (N : ℝ) ≤ (N : ℝ) * t ^ d := by nlinarith
    have hexp : (2 : ℝ) ^ N * Real.exp (-c * (N : ℝ) ^ d * t ^ d) ≤
        Real.exp 1 * Real.exp (-(t ^ d)) := by
      calc
        (2 : ℝ) ^ N * Real.exp (-c * (N : ℝ) ^ d * t ^ d) =
            Real.exp ((N : ℝ) * Real.log 2 - c * (N : ℝ) ^ d * t ^ d) := by
          rw [Real.exp_sub, Real.exp_nat_mul,
            Real.exp_log (by norm_num : (0 : ℝ) < 2),
            show -c * (N : ℝ) ^ d * t ^ d = -(c * (N : ℝ) ^ d * t ^ d) by ring,
            Real.exp_neg]
          ring
        _ ≤ Real.exp (1 - t ^ d) := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ N)]
        _ = Real.exp 1 * Real.exp (-(t ^ d)) := by
          rw [← Real.exp_add]
          congr 1
    exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal hexp)

/-- The actual Poisson cleaner has a finite positive-order displacement moment at
every fixed positive integer time. No spatial induction hypothesis is used. -/
theorem UnitPoissonCountLaw.cleaner_power_displacement_lintegral_finite
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) (hN : 0 < N)
    (q : ℝ) (hq : 0 < q) :
    (∫⁻ W : Path d,
      ENNReal.ofReal ((dist (W N) (W 0)) ^ q)
        ∂poissonGreedyLaw μ config start) < ⊤ := by
  let law := poissonGreedyLaw μ config start
  let f : Path d → ℝ := fun W => dist (W N) (W 0)
  let b : ℝ := unitBallCoefficient d / (2 * (N : ℝ) ^ d)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : 0 < b := div_pos (unitBallCoefficient_pos d) (by positivity)
  have htail (t : ℝ) (ht : 0 < t) :
      law {W | t < f W} ≤
        ENNReal.ofReal ((2 : ℝ) ^ N * Real.exp (-b * t ^ (d : ℝ))) := by
    let a : ℝ := t / N
    have ha : 0 < a := div_pos ht hNreal
    have hsub : {W : Path d | t < f W} ⊆ rangeEvent N a := by
      intro W hW
      refine ⟨N, le_rfl, ?_⟩
      dsimp [f, a] at hW ⊢
      rwa [mul_div_cancel₀ t hNreal.ne']
    calc
      law {W | t < f W} ≤ law (rangeEvent N a) := measure_mono hsub
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ N *
          Real.exp (-(unitBallCoefficient d * a ^ d) / 2)) :=
        UnitPoissonCountLaw.poisson_range_bound hProcess hc hd start N ha
      _ = ENNReal.ofReal ((2 : ℝ) ^ N * Real.exp (-b * t ^ (d : ℝ))) := by
        congr 2
        congr 1
        dsimp [b, a]
        rw [Real.rpow_natCast, div_pow]
        field_simp
  exact power_lintegral_finite_of_stretched_tail law f
    (((measurable_pi_apply N).dist (measurable_pi_apply 0)).aemeasurable)
    (Filter.Eventually.of_forall (fun _ => dist_nonneg))
    (by positivity) hb (by exact_mod_cast hd) hq htail

/-- A time-uniform moment bound after normalizing displacement by `K_d N²`.
The right side depends on `d` and `q`, but not on the horizon `N`. -/
theorem UnitPoissonCountLaw.cleaner_normalized_power_moment_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) (hN : 0 < N)
    (q : ℝ) (hq : 0 < q) :
    let K : ℝ := max 1 (4 / unitBallCoefficient d)
    (∫⁻ W : Path d,
      ENNReal.ofReal ((dist (W N) (W 0) / (K * (N : ℝ) ^ 2)) ^ q)
        ∂poissonGreedyLaw μ config start) ≤
      ENNReal.ofReal q *
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp 1 *
            (t ^ (q - 1) * Real.exp (-(t ^ d)))) := by
  dsimp
  let law := poissonGreedyLaw μ config start
  let K : ℝ := max 1 (4 / unitBallCoefficient d)
  let R : ℝ := K * (N : ℝ) ^ 2
  let f : Path d → ℝ := fun W => dist (W N) (W 0) / R
  have hκ : 0 < unitBallCoefficient d := unitBallCoefficient_pos d
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpow : K ≤ K ^ d := le_self_pow₀ hK1 (Nat.ne_of_gt hd)
  have hKfour : 4 / unitBallCoefficient d ≤ K := le_max_right _ _
  have h4 : (4 : ℝ) ≤ unitBallCoefficient d * K := by
    simpa only [mul_comm] using (div_le_iff₀ hκ).mp hKfour
  let c : ℝ := unitBallCoefficient d * K ^ d / 2
  have hc2 : 2 ≤ c := by
    dsimp [c]
    nlinarith [mul_le_mul_of_nonneg_left hKpow hκ.le]
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : 0 < R := mul_pos (by linarith) (by positivity)
  have hf : Measurable f :=
    (((measurable_pi_apply N).dist (measurable_pi_apply 0)).div_const R)
  have htail (t : ℝ) (ht : 0 < t) :
      law {W | t < f W} ≤
        ENNReal.ofReal (Real.exp 1 * Real.exp (-(t ^ d))) := by
    let a : ℝ := K * (N : ℝ) * t
    have ha : 0 < a := by dsimp [a]; positivity
    have hsub : {W : Path d | t < f W} ⊆ rangeEvent N a := by
      intro W hW
      refine ⟨N, le_rfl, ?_⟩
      have hh : R * t < dist (W N) (W 0) := by
        simpa only [mul_comm] using (lt_div_iff₀ hR).mp hW
      have heq : (N : ℝ) * a = R * t := by
        dsimp [a, R]
        ring
      rw [heq]
      exact hh
    have hraw : law {W | t < f W} ≤
        ENNReal.ofReal ((2 : ℝ) ^ N *
          Real.exp (-c * (N : ℝ) ^ d * t ^ d)) := by
      calc
        law {W | t < f W} ≤ law (rangeEvent N a) := measure_mono hsub
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ N *
            Real.exp (-(unitBallCoefficient d * a ^ d) / 2)) :=
          UnitPoissonCountLaw.poisson_range_bound hProcess hc hd start N ha
        _ = _ := by
          congr 2
          congr 1
          dsimp [c, a]
          rw [mul_pow, mul_pow]
          ring
    letI : IsProbabilityMeasure law := hProcess.greedyLaw_isProbabilityMeasure start
    have hprob : law {W | t < f W} ≤ 1 := by
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    exact (le_min hprob hraw).trans (uniform_poisson_tail_envelope d N hd hN hc2 ht)
  simpa [Real.rpow_natCast] using
    (power_lintegral_le_of_stretched_tail law f hf.aemeasurable
    (A := Real.exp 1) (b := 1) (p := (d : ℝ)) (q := q)
    (Filter.Eventually.of_forall (fun W => div_nonneg dist_nonneg hR.le))
    (by positivity) (by norm_num) (by exact_mod_cast hd) hq (by
      intro t ht
      simpa [Real.rpow_natCast] using htail t ht))

/-- A polynomial, uniform-in-time displacement-moment bound. Its `N^(2q)`
rate is sufficient for the exceptional-event estimate in Section 4.1. -/
theorem UnitPoissonCountLaw.cleaner_power_displacement_polynomial_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) (hN : 0 < N)
    (q : ℝ) (hq : 0 < q) :
    let K : ℝ := max 1 (4 / unitBallCoefficient d)
    (∫⁻ W : Path d,
      ENNReal.ofReal ((dist (W N) (W 0)) ^ q)
        ∂poissonGreedyLaw μ config start) ≤
      ENNReal.ofReal ((K * (N : ℝ) ^ 2) ^ q) *
        (ENNReal.ofReal q *
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp 1 *
              (t ^ (q - 1) * Real.exp (-(t ^ d))))) := by
  dsimp
  let K : ℝ := max 1 (4 / unitBallCoefficient d)
  let R : ℝ := K * (N : ℝ) ^ 2
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hR : 0 < R := mul_pos hK (by positivity)
  have heq (W : Path d) :
      ENNReal.ofReal ((dist (W N) (W 0)) ^ q) =
        ENNReal.ofReal (R ^ q) *
          ENNReal.ofReal ((dist (W N) (W 0) / R) ^ q) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    conv_lhs => rw [show dist (W N) (W 0) =
      R * (dist (W N) (W 0) / R) by field_simp]
    rw [Real.mul_rpow hR.le (div_nonneg dist_nonneg hR.le)]
  calc
    (∫⁻ W : Path d, ENNReal.ofReal ((dist (W N) (W 0)) ^ q)
        ∂poissonGreedyLaw μ config start) =
      ∫⁻ W : Path d, ENNReal.ofReal (R ^ q) *
        ENNReal.ofReal ((dist (W N) (W 0) / R) ^ q)
          ∂poissonGreedyLaw μ config start := by
        congr 1
        funext W
        exact heq W
    _ = ENNReal.ofReal (R ^ q) *
        (∫⁻ W : Path d,
          ENNReal.ofReal ((dist (W N) (W 0) / R) ^ q)
            ∂poissonGreedyLaw μ config start) := by
        rw [lintegral_const_mul']
        finiteness
    _ ≤ ENNReal.ofReal (R ^ q) *
        (ENNReal.ofReal q *
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp 1 *
              (t ^ (q - 1) * Real.exp (-(t ^ d))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact UnitPoissonCountLaw.cleaner_normalized_power_moment_bound
          hProcess hc hd start N hN q hq

/-- The constant in the polynomial moment bound is finite and independent
of the time horizon. -/
theorem cleaner_polynomial_moment_constant_finite
    (d : ℕ) (hd : 0 < d) (q : ℝ) (hq : 0 < q) :
    ENNReal.ofReal q *
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp 1 *
          (t ^ (q - 1) * Real.exp (-(t ^ d))))) < ⊤ := by
  have hGamma : IntegrableOn
      (fun t : ℝ => t ^ (q - 1) * Real.exp (-(t ^ d))) (Ioi 0) := by
    simpa [Real.rpow_natCast] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (by linarith : -1 < q - 1)
        (by exact_mod_cast hd : (0 : ℝ) < d)
        (by norm_num : (0 : ℝ) < 1))
  have hInt : IntegrableOn
      (fun t : ℝ => Real.exp 1 *
        (t ^ (q - 1) * Real.exp (-(t ^ d)))) (Ioi 0) :=
    hGamma.const_mul (Real.exp 1)
  have hlin :
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp 1 *
          (t ^ (q - 1) * Real.exp (-(t ^ d))))) < ⊤ := by
    convert hInt.lintegral_lt_top using 1
  exact ENNReal.mul_lt_top (by finiteness) hlin

theorem UnitPoissonCountLaw.cleaner_fourth_displacement_lintegral_finite
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) (hN : 0 < N) :
    (∫⁻ W : Path d,
      ENNReal.ofReal ((dist (W N) (W 0)) ^ (4 : ℝ))
        ∂poissonGreedyLaw μ config start) < ⊤ := by
  exact UnitPoissonCountLaw.cleaner_power_displacement_lintegral_finite
    hProcess hc hd start N hN 4 (by norm_num)

theorem UnitPoissonCountLaw.cleaner_fourth_displacement_integrable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) (hN : 0 < N) :
    Integrable (fun W : Path d => (dist (W N) (W 0)) ^ 4)
      (poissonGreedyLaw μ config start) := by
  have hm : Measurable (fun W : Path d => (dist (W N) (W 0)) ^ 4) :=
    (((measurable_pi_apply N).dist (measurable_pi_apply 0)).pow_const 4)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun W : Path d => pow_nonneg (dist_nonneg) 4))).2
  have heq (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) :=
    Real.rpow_natCast x 4
  simpa only [heq] using
    UnitPoissonCountLaw.cleaner_fourth_displacement_lintegral_finite
      hProcess hc hd start N hN

/-- Real-integral form of the polynomial fourth-moment estimate. -/
theorem UnitPoissonCountLaw.cleaner_fourth_displacement_integral_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) (hN : 0 < N) :
    let K : ℝ := max 1 (4 / unitBallCoefficient d)
    let C : ℝ≥0∞ := ENNReal.ofReal (4 : ℝ) *
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp 1 *
          (t ^ ((4 : ℝ) - 1) * Real.exp (-(t ^ d)))))
    (∫ W : Path d, (dist (W N) (W 0)) ^ 4
      ∂poissonGreedyLaw μ config start) ≤
        (K * (N : ℝ) ^ 2) ^ 4 * C.toReal := by
  dsimp
  let K : ℝ := max 1 (4 / unitBallCoefficient d)
  let R : ℝ := K * (N : ℝ) ^ 2
  let C : ℝ≥0∞ := ENNReal.ofReal (4 : ℝ) *
    (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp 1 *
        (t ^ ((4 : ℝ) - 1) * Real.exp (-(t ^ d)))))
  have hI := UnitPoissonCountLaw.cleaner_fourth_displacement_integrable
    hProcess hc hd start N hN
  have hnonneg : 0 ≤ᵐ[poissonGreedyLaw μ config start]
      (fun W : Path d => (dist (W N) (W 0)) ^ 4) :=
    Filter.Eventually.of_forall (fun W => pow_nonneg dist_nonneg 4)
  have hC : C < ⊤ :=
    cleaner_polynomial_moment_constant_finite d hd 4 (by norm_num)
  have hK : 0 ≤ K := (zero_le_one).trans (le_max_left _ _)
  have hR : 0 ≤ R := mul_nonneg hK (by positivity)
  have hpoly :
      (∫⁻ W : Path d,
        ENNReal.ofReal ((dist (W N) (W 0)) ^ (4 : ℝ))
          ∂poissonGreedyLaw μ config start) ≤
        ENNReal.ofReal (R ^ (4 : ℝ)) * C := by
    exact UnitPoissonCountLaw.cleaner_power_displacement_polynomial_bound
      hProcess hc hd start N hN 4 (by norm_num)
  have hbound : ENNReal.ofReal (R ^ (4 : ℝ)) * C < ⊤ :=
    ENNReal.mul_lt_top (by finiteness) hC
  have heq (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := Real.rpow_natCast x 4
  simp only [heq] at hpoly hbound
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnonneg] at hpoly
  have hle := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hbound.ne).2 hpoly
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun W => pow_nonneg dist_nonneg 4)),
    ENNReal.toReal_ofReal_mul _ _ (pow_nonneg hR 4)] using hle

/-- A unit directional coordinate inherits the actual cleaner's fourth
moment bound. -/
theorem UnitPoissonCountLaw.cleaner_directional_fourth_integral_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) (hN : 0 < N)
    (e : Space d) (he : ‖e‖ = 1) :
    let K : ℝ := max 1 (4 / unitBallCoefficient d)
    let C : ℝ≥0∞ := ENNReal.ofReal (4 : ℝ) *
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp 1 *
          (t ^ ((4 : ℝ) - 1) * Real.exp (-(t ^ d)))))
    (∫ W : Path d, ⟪e, W N - W 0⟫ ^ 4
      ∂poissonGreedyLaw μ config start) ≤
        (K * (N : ℝ) ^ 2) ^ 4 * C.toReal := by
  have h4 := UnitPoissonCountLaw.cleaner_fourth_displacement_integrable
    hProcess hc hd start N hN
  have hpoint (W : Path d) :
      ⟪e, W N - W 0⟫ ^ 4 ≤ (dist (W N) (W 0)) ^ 4 := by
    have hi := abs_real_inner_le_norm e (W N - W 0)
    rw [he, one_mul, ← dist_eq_norm] at hi
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hi 4
    simpa only [← abs_pow, abs_of_nonneg (by positivity :
      0 ≤ ⟪e, W N - W 0⟫ ^ 4)] using hpow
  have hproj : Integrable
      (fun W : Path d => ⟪e, W N - W 0⟫ ^ 4)
      (poissonGreedyLaw μ config start) := by
    apply h4.mono' (by fun_prop)
    apply Filter.Eventually.of_forall
    intro W
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ ⟪e, W N - W 0⟫ ^ 4)]
    exact hpoint W
  exact (integral_mono hproj h4 hpoint).trans
    (UnitPoissonCountLaw.cleaner_fourth_displacement_integral_bound
      hProcess hc hd start N hN)

theorem UnitPoissonCountLaw.cleaner_origin_directional_fourth_integral_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (N : ℕ) (hN : 0 < N)
    (e : Space d) (he : ‖e‖ = 1) :
    let K : ℝ := max 1 (4 / unitBallCoefficient d)
    let C : ℝ≥0∞ := ENNReal.ofReal (4 : ℝ) *
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp 1 *
          (t ^ ((4 : ℝ) - 1) * Real.exp (-(t ^ d)))))
    (∫ W : Path d, ⟪e, W N⟫ ^ 4
      ∂poissonGreedyLaw μ config 0) ≤
        (K * (N : ℝ) ^ 2) ^ 4 * C.toReal := by
  have hstart := hProcess.greedyLaw_starts_ae (0 : Space d)
  have hsame : ∀ᵐ W ∂poissonGreedyLaw μ config 0,
      ⟪e, W N⟫ ^ 4 = ⟪e, W N - W 0⟫ ^ 4 := by
    filter_upwards [hstart] with W hW
    simp [hW]
  rw [integral_congr_ae hsame]
  exact UnitPoissonCountLaw.cleaner_directional_fourth_integral_bound
    hProcess hc hd 0 N hN e he

theorem UnitPoissonCountLaw.cleaner_origin_directional_fourth_integrable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (N : ℕ) (hN : 0 < N)
    (e : Space d) (he : ‖e‖ = 1) :
    Integrable (fun W : Path d => ⟪e, W N⟫ ^ 4)
      (poissonGreedyLaw μ config 0) := by
  have h4 := UnitPoissonCountLaw.cleaner_fourth_displacement_integrable
    hProcess hc hd 0 N hN
  have hdisp : Integrable (fun W : Path d => ⟪e, W N - W 0⟫ ^ 4)
      (poissonGreedyLaw μ config 0) := by
    apply h4.mono' (by fun_prop)
    apply Filter.Eventually.of_forall
    intro W
    have hi := abs_real_inner_le_norm e (W N - W 0)
    rw [he, one_mul, ← dist_eq_norm] at hi
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hi 4
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ ⟪e, W N - W 0⟫ ^ 4)]
    simpa only [← abs_pow, abs_of_nonneg (by positivity :
      0 ≤ ⟪e, W N - W 0⟫ ^ 4)] using hpow
  have hsame : (fun W : Path d => ⟪e, W N - W 0⟫ ^ 4) =ᵐ[
      poissonGreedyLaw μ config 0] (fun W => ⟪e, W N⟫ ^ 4) := by
    filter_upwards [hProcess.greedyLaw_starts_ae (0 : Space d)] with W hW
    simp [hW]
  exact hdisp.congr hsame

/-- Fixed-time second moments are defined for the actual cleaner. -/
theorem UnitPoissonCountLaw.cleaner_second_displacement_integrable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) (hN : 0 < N) :
    Integrable (fun W : Path d => (dist (W N) (W 0)) ^ 2)
      (poissonGreedyLaw μ config start) := by
  letI : IsProbabilityMeasure (poissonGreedyLaw μ config start) :=
    hProcess.greedyLaw_isProbabilityMeasure start
  have h4 := UnitPoissonCountLaw.cleaner_fourth_displacement_integrable
    hProcess hc hd start N hN
  apply ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro W
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg dist_nonneg 2)]
  change (dist (W N) (W 0)) ^ 2 ≤ 1 + (dist (W N) (W 0)) ^ 4
  have hsq := sq_nonneg ((dist (W N) (W 0)) ^ 2 - 1)
  nlinarith [sq_nonneg ((dist (W N) (W 0)) ^ 2)]

end Capacity.Draft928
