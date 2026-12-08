import Paper62.OrdinaryJoinMoment

/-! Transferring the cutoff approximation in second moment on the common stream. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- The ordinary and cutoff endpoints differ in L² by at most `a_d exp(-d)`,
simultaneously as a bound for every deterministic time through the base. -/
theorem ordinary_cutoff_L2_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      let a := unitVolumeRadius d
      ∀ m ≤ baseHorizon α d, eLpNorm (fun w =>
        intervalPath config 0 (fun j => (w j).1) m - (sampledCutoffRun a config (0,∅) w m).1) 2
        (cutoffInnovationLaw hd μ) ≤ ENNReal.ofReal (a*Real.exp (-(d : ℝ))) := by
  obtain ⟨h₀,hpos,hagr⟩ := ordinary_cutoff_agreement_through_base.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ hp₁ hh α hα hhα
  filter_upwards [hagr h₁ hp₁ hh α hα hhα,eventually_ge_atTop 100,
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 (Real.one_lt_exp_iff.mpr hα)).bound
      (by norm_num : (0 : ℝ) < 1)] with d hagr hdim hexp
  intro hd Ω _ μ _ config hp hc a m hm
  let := uniformDirection_probability hd
  let N := baseHorizon α d
  let H := Real.log (4*N)
  let P := cutoffInnovationLaw hd μ
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi (fun _ : ℕ => μ.prod (uniformDirection d))))
  let f (w : ℕ → Ω × sphere (0 : Space d) 1) (j : ℕ) := (w j).1
  let W := intervalEndpoint config 0 m ∘ f
  let Y (w : ℕ → Ω × sphere (0 : Space d) 1) := (sampledCutoffRun a config (0,∅) w m).1
  have hf : Measurable f := measurable_pi_lambda _ (fun j => measurable_fst.comp (measurable_pi_apply j))
  have hev : Measurable (intervalEndpoint config 0 m) :=
    (measurable_pi_apply m).comp (measurable_intervalPath hc 0)
  have hW := hev.comp hf
  have hY : Measurable Y := sampledCutoffRun_tip_measurable a hc (0,∅) MeasurableSet.empty m
  let B := {w | W w ≠ Y w}
  have hB : MeasurableSet B := (measurableSet_eq_fun hW hY).compl
  have hfail : P B ≤ ENNReal.ofReal (Real.exp (-H^8)) :=
    (measure_mono (fun w hw => Or.inr ⟨m,hm,hw⟩)).trans (hagr hd hp hc)
  have hmap : P.map f = Measure.infinitePi (fun _ : ℕ => μ) := by
    simpa [P,f,cutoffInnovationLaw] using Measure.infinitePi_map_pi
      (fun _ : ℕ => μ.prod (uniformDirection d)) (f := fun _ => Prod.fst) (fun _ => measurable_fst)
  have hN := (baseHorizon_spec α d).1.1.2
  have hN₀ : 0 < (N : ℝ) := (Real.exp_pos _).trans hN
  have hN₁ : (1 : ℝ) ≤ N := (Real.one_le_exp (Real.exp_pos _).le).trans hN.le
  have hdH : (d : ℝ) ≤ H := by
    have hlarge : (d : ℝ) ≤ Real.exp (α*d) := by
      rw [mul_comm,Real.exp_nat_mul]
      simpa [Real.norm_of_nonneg,(Real.exp_pos α).le] using hexp
    apply hlarge.trans ((Real.le_log_iff_exp_le (by positivity)).mpr ?_)
    linarith only [hN,hN₀]
  have hH : 100 ≤ H := (show (100 : ℝ) ≤ d by exact_mod_cast hdim).trans hdH
  have ha : 0 < a := unitVolumeRadius_pos d
  have hw4 : eLpNorm W 4 P ≤ ENNReal.ofReal (40*a*N^2) := by
    change eLpNorm (intervalEndpoint config 0 m ∘ f) 4 P ≤ _
    rw [← eLpNorm_map_measure hev.aestronglyMeasurable hf.aemeasurable,hmap]
    have h := intervalEndpoint_Lp hp hc hd 0 m N hm (q := 4) (by norm_num)
    norm_num only [ENNReal.ofReal_ofNat] at h
    apply h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hbase : (1 : ℝ) ≤ (N : ℝ)+4 := by linarith
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hx := (Real.rpow_le_rpow_of_exponent_le hbase (inv_le_one_of_one_le₀ hd₁)).trans_eq
      (Real.rpow_one _)
    change 8*(N : ℝ)*a*((N : ℝ)+4)^((d : ℝ)⁻¹) ≤ 40*a*(N : ℝ)^2
    have hy := hx.trans (show (N : ℝ)+4 ≤ 5*N by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ 8*(N : ℝ)*a by positivity)]
  have hy4 : eLpNorm Y 4 P ≤ ENNReal.ofReal (2*a*N^2) := by
    apply (eLpNorm_le_of_ae_bound (p := 4) (μ := P) (C := 2*a*N^2) ?_).trans_eq (by simp)
    apply ae_of_all
    intro w
    have h := cutoffRun_dist_start ha.le (0,∅) (fun i => config (w i).1) (fun i => (w i).2) m
    change ‖Y w‖ ≤ _
    change dist (Y w) 0 ≤ _ at h
    rw [dist_zero_right] at h
    apply h.trans
    have hn : (m : ℝ) ≤ N := Nat.cast_le.mpr hm
    have hn' : (N : ℝ) ≤ (N : ℝ)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right (hn.trans hn') ha.le, mul_nonneg ha.le (sq_nonneg (N : ℝ))]
  have hrough := (eLpNorm_sub_le hW.aestronglyMeasurable hY.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans
    (add_le_add hw4 hy4)
  have hid : B.indicator (W-Y) = W-Y := by
    funext w
    by_cases hw : W w = Y w <;> simp [B,hw]
  change eLpNorm (W-Y) 2 P ≤ _
  rw [← hid,eLpNorm_indicator_eq_eLpNorm_restrict hB]
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict B)
    (by norm_num : (2 : ℝ≥0∞) ≤ 4) (hW.sub hY).aestronglyMeasurable
  rw [Measure.restrict_apply_univ] at hcomp
  norm_num only [ENNReal.toReal_ofNat,show 1/(2 : ℝ)-1/4=1/4 by norm_num] at hcomp
  apply hcomp.trans
  apply (mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans hrough)
    (ENNReal.rpow_le_rpow hfail (by norm_num : (0 : ℝ) ≤ 1/4))).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le
    (by norm_num),← ENNReal.ofReal_mul (by positivity),← Real.exp_mul]
  apply ENNReal.ofReal_le_ofReal
  have hNexp : Real.exp H = 4*N := Real.exp_log (by positivity)
  have hpow : 42*(N : ℝ)^2 ≤ Real.exp (3*H) := by
    have he : Real.exp (3*H) = Real.exp H^3 := by simpa using Real.exp_nat_mul H 3
    rw [he]
    have h₄₂ : 42 ≤ Real.exp H := by linarith only [Real.add_one_le_exp H,hH]
    calc
      _ ≤ Real.exp H * (Real.exp H)^2 := by gcongr; linarith only [hNexp,hN₀]
      _ = _ := by ring
  have hscale : 3*H + -H^8*(1/4) ≤ -(d : ℝ) := by
    have h7 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hH 7
    have hh := mul_le_mul_of_nonneg_right (show 16 ≤ H^7 by linarith only [h7]) (by linarith : 0 ≤ H)
    nlinarith only [hh,hdH]
  have he := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-H^8*(1/4))).le
  rw [← Real.exp_add] at he
  have hh := mul_le_mul_of_nonneg_left (he.trans (Real.exp_le_exp.mpr hscale)) ha.le
  linarith only [hh]

end Capacity.Paper62
