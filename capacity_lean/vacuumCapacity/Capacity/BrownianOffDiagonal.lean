import Capacity.BrownianCubeBounds

/-! Off-diagonal endpoint bounds uniform in the elapsed time. The spatial
separation supplies a density bound proportional to inverse distance cubed;
the endpoint cube volume is retained. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

private theorem radial_gaussian_decay {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 * Real.exp (-(u ^ 2 / 8)) ≤ 128 := by
  by_cases hu1 : u ≤ 1
  · have he : Real.exp (-(u ^ 2 / 8)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hp : u ^ 3 ≤ 1 := pow_le_one₀ hu hu1
    calc
      _ ≤ u ^ 3 * 1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ 128 := by nlinarith
  · have hu1 : 1 ≤ u := le_of_not_ge hu1
    have he := Real.pow_div_factorial_le_exp (u ^ 2 / 8) (by positivity) 2
    norm_num at he
    have hp : u ^ 3 ≤ u ^ 4 := by nlinarith [mul_nonneg (pow_nonneg hu 3) (sub_nonneg.mpr hu1)]
    have h : u ^ 3 ≤ 128 * Real.exp (u ^ 2 / 8) := by nlinarith
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr h

theorem gaussian_off_diagonal_time_bound {t D : ℝ} (ht : 0 < t) (hD : 0 < D) :
    Real.exp (-(D ^ 2 / (8 * t))) / (Real.sqrt t) ^ 3 ≤ 128 / D ^ 3 := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h := radial_gaussian_decay (div_nonneg hD.le hs.le)
  have he : (D / Real.sqrt t) ^ 2 / 8 = D ^ 2 / (8 * t) := by
    rw [div_pow, Real.sq_sqrt ht.le]
    ring
  rw [he] at h
  apply (div_le_div_iff₀ (pow_pos hs _) (pow_pos hD _)).mpr
  have hh := (div_le_iff₀ (pow_pos hs 3)).mp
    (show D ^ 3 * Real.exp (-(D ^ 2 / (8 * t))) / (Real.sqrt t) ^ 3 ≤ 128 by
      simpa only [div_pow, div_mul_eq_mul_div] using h)
  nlinarith

theorem gaussian_interval_mass_off_diagonal {v : ℝ≥0} (hv : 0 < v)
    {a r D : ℝ} (hr : 0 ≤ r) (hD : 0 < D) (hfar : D ≤ |a|) (hsmall : 2 * r ≤ D) :
    (gaussianReal 0 v).real (Icc (a - r) (a + r)) ≤
      (2 * r / Real.sqrt v) * Real.exp (-(D ^ 2 / (8 * v))) := by
  have hpdf (x : ℝ) (hx : x ∈ Icc (a - r) (a + r)) :
      gaussianPDFReal 0 v x ≤ (1 / Real.sqrt v) * Real.exp (-(D ^ 2 / (8 * v))) := by
    have hnear : |x - a| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have htri := abs_add_le (a - x) x
    rw [sub_add_cancel, abs_sub_comm] at htri
    have hnorm : D / 2 ≤ |x| := by linarith
    have hsq : D ^ 2 / 4 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ Real.exp (-(D ^ 2 / (8 * v))) := by
      apply Real.exp_le_exp.mpr
      have hvR : (0 : ℝ) < v := hv
      rw [neg_div, neg_le_neg_iff]
      apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 8 * v)
        (by positivity : (0 : ℝ) < 2 * v)).mpr
      simp only [sub_zero]
      nlinarith [mul_le_mul_of_nonneg_right hsq hvR.le]
    have hnormpdf : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ 1 / Real.sqrt v := by
      rw [← one_div]
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hv)
      apply Real.sqrt_le_sqrt
      calc
        (v : ℝ) ≤ 4 * v := by nlinarith [v.coe_nonneg]
        _ ≤ 2 * Real.pi * v := mul_le_mul_of_nonneg_right
          (by linarith [Real.two_le_pi]) v.coe_nonneg
    exact mul_le_mul hnormpdf hexp (Real.exp_nonneg _) (by positivity)
  have hi : (∫ x in Icc (a - r) (a + r), gaussianPDFReal 0 v x) ≤
      ∫ _ : ℝ in Icc (a - r) (a + r),
        (1 / Real.sqrt v) * Real.exp (-(D ^ 2 / (8 * v))) := by
    exact setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
      (integrableOn_const (μ := volume) isCompact_Icc.measure_lt_top.ne) measurableSet_Icc hpdf
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hi
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv.ne',
    ENNReal.toReal_ofReal (integral_nonneg (fun x ↦ gaussianPDFReal_nonneg 0 v x))]
  convert hi using 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : Fin 3 → ℝ≥0 → Ω → ℝ}

theorem brownian_three_cube_off_diagonal
    (hB : IsBrownianFamily B P) (t : ℝ≥0) (z : Fin 3 → ℝ)
    {r D : ℝ} (hr : 0 ≤ r) (hD : 0 < D) (hfar : D ≤ |z 0|) (hsmall : 2 * r ≤ D) :
    P.real {ω | (fun i ↦ B i t ω) ∈ coordinateCube z r} ≤ 1024 * r ^ 3 / D ^ 3 := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  by_cases ht : t = 0
  · subst t
    have hz : P {ω | (fun i ↦ B i 0 ω) ∈ coordinateCube z r} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [(hB.coordinate 0).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
      intro hc
      have h := hc 0
      change |B 0 0 ω - z 0| ≤ r at h
      rw [hω, zero_sub, abs_neg] at h
      linarith
    rw [Measure.real, hz, ENNReal.toReal_zero]
    positivity
  have ht : 0 < t := pos_iff_ne_zero.mpr ht
  let I := fun i ↦ Icc (z i - r) (z i + r)
  let b : ℝ := 2 * r / Real.sqrt t
  let e : ℝ := Real.exp (-(D ^ 2 / (8 * t)))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hind := hB.independent_coordinates.comp (fun _ f ↦ f t) (fun _ ↦ measurable_pi_apply t)
  have heq : {ω | (fun i ↦ B i t ω) ∈ coordinateCube z r} =
      ⋂ i : Fin 3, (B i t) ⁻¹' I i := by
    ext ω
    simp only [coordinateCube, mem_ofPred_eq, mem_iInter, mem_preimage, I, mem_Icc, abs_le]
    exact forall_congr' fun i ↦ by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hm := hind.measure_inter_preimage_eq_mul Finset.univ (sets := I) (fun _ _ ↦ measurableSet_Icc)
  simp only [Finset.mem_univ, iInter_true, Function.comp_def] at hm
  have hi i : (P ((B i t) ⁻¹' I i)).toReal ≤ b := by
    change P.real {ω | B i t ω ∈ Icc (z i - r) (z i + r)} ≤ _
    rw [((hB.coordinate i).toIsPreBrownianReal.hasLaw_eval t).measureReal_eq
      (p := fun v ↦ v ∈ Icc (z i - r) (z i + r)) measurableSet_Icc]
    exact gaussian_interval_mass_upper ht 0 (z i) hr
  have h0 : (P ((B 0 t) ⁻¹' I 0)).toReal ≤ b * e := by
    change P.real {ω | B 0 t ω ∈ Icc (z 0 - r) (z 0 + r)} ≤ _
    rw [((hB.coordinate 0).toIsPreBrownianReal.hasLaw_eval t).measureReal_eq
      (p := fun v ↦ v ∈ Icc (z 0 - r) (z 0 + r)) measurableSet_Icc]
    exact gaussian_interval_mass_off_diagonal ht hr hD hfar hsmall
  rw [heq, Measure.real, hm, ENNReal.toReal_prod, Fin.prod_univ_three]
  calc
    _ ≤ (b * e) * b * b := mul_le_mul
      (mul_le_mul h0 (hi 1) ENNReal.toReal_nonneg (mul_nonneg hb (Real.exp_nonneg _)))
      (hi 2) ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg hb (Real.exp_nonneg _)) hb)
    _ = 8 * r ^ 3 * (Real.exp (-(D ^ 2 / (8 * t))) / (Real.sqrt t) ^ 3) := by dsimp [b, e]; ring
    _ ≤ 8 * r ^ 3 * (128 / D ^ 3) := mul_le_mul_of_nonneg_left
      (gaussian_off_diagonal_time_bound ht hD) (by positivity)
    _ = _ := by ring

end Capacity
