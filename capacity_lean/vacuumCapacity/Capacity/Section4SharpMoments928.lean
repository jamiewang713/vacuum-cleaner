import Capacity.Section4Moments928

/-! The maximal moment bound stated in Section 4.1. The normalization is
`K_d * N^(1+1/d)`, so the time exponent is `q+q/d`, including the maximum
over all times through N. No induction hypotheses are used. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Capacity.Draft928

def cleanerMaxDisplacement928 {d : ℕ} (N : ℕ) (W : Path d) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun k => dist (W k) (W 0))

theorem measurable_cleanerMaxDisplacement928 {d : ℕ} (N : ℕ) :
    Measurable (cleanerMaxDisplacement928 (d := d) N) :=
  Finset.measurable_range_sup'' (fun k _ =>
    (measurable_pi_apply k).dist (measurable_pi_apply 0))

theorem cleanerMaxDisplacement928_nonneg {d : ℕ} (N : ℕ) (W : Path d) :
    0 ≤ cleanerMaxDisplacement928 N W := by
  have h := Finset.le_sup' (fun k => dist (W k) (W 0))
    (show 0 ∈ Finset.range (N + 1) by simp)
  exact dist_nonneg.trans h

theorem cleanerMaxDisplacement928_event {d : ℕ} (N : ℕ) (a : ℝ) :
    {W : Path d | (N : ℝ) * a < cleanerMaxDisplacement928 N W} = rangeEvent N a := by
  ext W
  simp only [cleanerMaxDisplacement928, rangeEvent, mem_setOf_eq, Finset.lt_sup'_iff,
    Finset.mem_range, Nat.lt_succ_iff]

theorem sharp_poisson_tail_envelope928
    (d N : ℕ) (hN : 0 < N) {c t : ℝ} (hc : 2 ≤ c) (ht : 0 < t) :
    min 1 (ENNReal.ofReal ((2 : ℝ) ^ N * Real.exp (-c * N * t ^ d))) ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-(t ^ d))) := by
  simpa only [pow_one] using uniform_poisson_tail_envelope 1 N
    (by norm_num) hN hc (pow_pos ht d)

/-- Uniform maximal moment after the sharp polynomial normalization. -/
theorem UnitPoissonCountLaw.cleaner_normalized_max_moment_bound928
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) (hN : 0 < N)
    (q : ℝ) (hq : 0 < q) :
    let K : ℝ := max 1 (4 / unitBallCoefficient d)
    (∫⁻ W : Path d,
      ENNReal.ofReal ((cleanerMaxDisplacement928 N W /
        (K * (N : ℝ) ^ (1 + (d : ℝ)⁻¹))) ^ q)
        ∂poissonGreedyLaw μ config start) ≤
      ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp 1 * (t ^ (q - 1) * Real.exp (-(t ^ d)))) := by
  dsimp
  let law := poissonGreedyLaw μ config start
  let K : ℝ := max 1 (4 / unitBallCoefficient d)
  let R : ℝ := K * (N : ℝ) ^ (1 + (d : ℝ)⁻¹)
  let f : Path d → ℝ := fun W => cleanerMaxDisplacement928 N W / R
  let c : ℝ := unitBallCoefficient d * K ^ d / 2
  have hκ := unitBallCoefficient_pos d
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hKpow : K ≤ K ^ d := le_self_pow₀ hK1 hd.ne'
  have h4 : (4 : ℝ) ≤ unitBallCoefficient d * K := by
    have h := (div_le_iff₀ hκ).mp (show 4 / unitBallCoefficient d ≤ K from le_max_right _ _)
    nlinarith
  have hc2 : 2 ≤ c := by
    dsimp [c]
    nlinarith [mul_le_mul_of_nonneg_left hKpow hκ.le]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : 0 < R := mul_pos hK (Real.rpow_pos_of_pos hNR _)
  have hf : Measurable f := (measurable_cleanerMaxDisplacement928 N).div_const R
  have htail (t : ℝ) (ht : 0 < t) :
      law {W | t < f W} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-(t ^ d))) := by
    let a : ℝ := K * (N : ℝ) ^ (d : ℝ)⁻¹ * t
    have ha : 0 < a := by dsimp [a]; positivity
    have heq : (N : ℝ) * a = R * t := by
      dsimp [a, R]
      rw [Real.rpow_add hNR, Real.rpow_one]
      ring
    have hsub : {W : Path d | t < f W} ⊆ rangeEvent N a := by
      intro W hW
      rw [← cleanerMaxDisplacement928_event]
      change (N : ℝ) * a < cleanerMaxDisplacement928 N W
      rw [heq]
      exact (mul_comm R t).trans_lt ((lt_div_iff₀ hR).mp hW)
    have hraw : law {W | t < f W} ≤
        ENNReal.ofReal ((2 : ℝ) ^ N * Real.exp (-c * N * t ^ d)) := by
      apply (measure_mono hsub).trans
      apply (UnitPoissonCountLaw.poisson_range_bound hProcess hc hd start N ha).trans_eq
      congr 2
      congr 1
      dsimp [a, c]
      rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hNR.le hd.ne']
      ring
    letI : IsProbabilityMeasure law := hProcess.greedyLaw_isProbabilityMeasure start
    have hprob : law {W | t < f W} ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (by simp)
    exact (le_min hprob hraw).trans (sharp_poisson_tail_envelope928 d N hN hc2 ht)
  simpa only [Real.rpow_natCast, one_mul, neg_mul, f, R] using
    power_lintegral_le_of_stretched_tail law f hf.aemeasurable
      (A := Real.exp 1) (b := 1) (p := (d : ℝ)) (q := q)
      (Filter.Eventually.of_forall (fun W => div_nonneg
        (cleanerMaxDisplacement928_nonneg N W) hR.le))
      (by positivity) (by norm_num) (by exact_mod_cast hd) hq (by
        intro t ht
        simpa only [Real.rpow_natCast, neg_mul, one_mul] using htail t ht)

/-- The maximal `N^(q+q/d)` bound, with its time-independent finite constant
displayed as a layer-cake integral. -/
theorem UnitPoissonCountLaw.cleaner_max_power_moment_sharp928
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) (hN : 0 < N)
    (q : ℝ) (hq : 0 < q) :
    let K : ℝ := max 1 (4 / unitBallCoefficient d)
    (∫⁻ W : Path d, ENNReal.ofReal (cleanerMaxDisplacement928 N W ^ q)
        ∂poissonGreedyLaw μ config start) ≤
      ENNReal.ofReal (K ^ q * (N : ℝ) ^ (q + q / d)) *
        (ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp 1 * (t ^ (q - 1) * Real.exp (-(t ^ d))))) := by
  dsimp
  let K : ℝ := max 1 (4 / unitBallCoefficient d)
  let R : ℝ := K * (N : ℝ) ^ (1 + (d : ℝ)⁻¹)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hR : 0 < R := mul_pos hK (Real.rpow_pos_of_pos hNR _)
  have heq (W : Path d) :
      ENNReal.ofReal (cleanerMaxDisplacement928 N W ^ q) =
        ENNReal.ofReal (R ^ q) *
          ENNReal.ofReal ((cleanerMaxDisplacement928 N W / R) ^ q) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    conv_lhs => rw [show cleanerMaxDisplacement928 N W =
      R * (cleanerMaxDisplacement928 N W / R) by field_simp]
    rw [Real.mul_rpow hR.le (div_nonneg (cleanerMaxDisplacement928_nonneg N W) hR.le)]
  have hp : R ^ q = K ^ q * (N : ℝ) ^ (q + q / d) := by
    dsimp [R]
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hNR.le _), ← Real.rpow_mul hNR.le]
    congr 2
    ring
  simp_rw [heq]
  rw [lintegral_const_mul' _ _ (by finiteness), ← hp]
  exact mul_le_mul_of_nonneg_left
    (UnitPoissonCountLaw.cleaner_normalized_max_moment_bound928 hProcess hc hd start N hN q hq)
    (by positivity)

/-- The manuscript's finite constant exists uniformly in time and start. -/
theorem UnitPoissonCountLaw.cleaner_max_power_moment_polynomial928
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (q : ℝ) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (start : Space d) (N : ℕ), 0 < N →
      (∫⁻ W : Path d, ENNReal.ofReal (cleanerMaxDisplacement928 N W ^ q)
        ∂poissonGreedyLaw μ config start) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (q + q / d)) := by
  let K : ℝ := max 1 (4 / unitBallCoefficient d)
  let B : ℝ≥0∞ := ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
    ENNReal.ofReal (Real.exp 1 * (t ^ (q - 1) * Real.exp (-(t ^ d))))
  have hB : B < ⊤ := cleaner_polynomial_moment_constant_finite d hd q hq
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K ^ q * B.toReal, by positivity, ?_⟩
  intro start N hN
  apply (UnitPoissonCountLaw.cleaner_max_power_moment_sharp928 hProcess hc hd start N hN q hq).trans_eq
  change ENNReal.ofReal (K ^ q * (N : ℝ) ^ (q + q / d)) * B = _
  rw [← ENNReal.ofReal_toReal hB.ne, ← ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring

/-- Integrability and the real expectation bound for the maximum, uniformly
over every deterministic starting position. -/
theorem UnitPoissonCountLaw.cleaner_max_power_integral_sharp928
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (q : ℝ) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (start : Space d) (N : ℕ), 0 < N →
      Integrable (fun W : Path d => cleanerMaxDisplacement928 N W ^ q)
        (poissonGreedyLaw μ config start) ∧
      (∫ W : Path d, cleanerMaxDisplacement928 N W ^ q
        ∂poissonGreedyLaw μ config start) ≤ C * (N : ℝ) ^ (q + q / d) := by
  obtain ⟨C, hC, hbound⟩ := UnitPoissonCountLaw.cleaner_max_power_moment_polynomial928
    hProcess hc hd q hq
  refine ⟨C, hC, ?_⟩
  intro start N hN
  have hm : Measurable (fun W : Path d => cleanerMaxDisplacement928 N W ^ q) :=
    (measurable_cleanerMaxDisplacement928 N).pow_const q
  have hnonneg : 0 ≤ᵐ[poissonGreedyLaw μ config start]
      (fun W : Path d => cleanerMaxDisplacement928 N W ^ q) :=
    Filter.Eventually.of_forall (fun W => Real.rpow_nonneg
      (cleanerMaxDisplacement928_nonneg N W) q)
  have hi : Integrable (fun W : Path d => cleanerMaxDisplacement928 N W ^ q)
      (poissonGreedyLaw μ config start) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal hnonneg).2
    exact (hbound start N hN).trans_lt (by finiteness)
  refine ⟨hi, ?_⟩
  have h := hbound start N hN
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))).mp h

end Capacity.Draft928
