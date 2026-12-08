import Paper62.MaximalMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Integrating the geometric join tail for all real moment orders. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity.Paper62

private theorem half_pow_eq_exp (k : ℕ) :
    (1/2 : ℝ)^k = Real.exp (-(k : ℝ)*Real.log 2) := by
  rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  simp

theorem geometric_tail_Lp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ) (hF : Measurable F) (h₀ : ∀ w, 0 ≤ F w)
    {r p : ℝ} (hr : 0 < r) (hp : 2 ≤ p)
    (htail : ∀ k : ℕ, μ {w | r*k < F w} ≤ 5*(1/2 : ℝ≥0∞)^k) :
    eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (16*r*p) := by
  have hp₀ : 0 < p := by linarith
  let R := 8*r*p
  have hR : 0 < R := by dsimp [R]; positivity
  let f (w : Ω) := F w / R
  have hf : Measurable f := hF.div_const R
  have hpos (w : Ω) : 0 ≤ f w := div_nonneg (h₀ w) hR.le
  have hdist (t : ℝ) (ht : 1 < t) : μ {w | t < f w ^ p} ≤ ENNReal.ofReal (t^(-2 : ℝ)) := by
    have ht₀ : 0 < t := zero_lt_one.trans ht
    let u := t^p⁻¹
    let k := ⌊8*p*u⌋₊
    have hu : 0 ≤ u := Real.rpow_nonneg ht₀.le _
    have hk : (k : ℝ) ≤ 8*p*u := Nat.floor_le (by positivity)
    have hk' : 8*p*u < (k : ℝ)+1 := Nat.lt_floor_add_one _
    have hsub : {w | t < f w ^ p} ⊆ {w | r*k < F w} := by
      intro w hw
      have h := (lt_div_iff₀ hR).mp ((Real.rpow_inv_lt_iff_of_pos ht₀.le (hpos w) hp₀).mpr hw)
      apply (mul_le_mul_of_nonneg_left hk hr.le).trans_lt
      change _ < F w
      dsimp [R] at h
      linarith only [h]
    have hlog : Real.log t + p ≤ p*u := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (Real.log t*p⁻¹)) hp₀.le
      rw [← Real.rpow_def_of_pos ht₀] at h
      dsimp [u]
      field_simp [hp₀.ne'] at h ⊢
      linarith only [h]
    have hklog := mul_le_mul_of_nonneg_left
      (show (1/2 : ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg k)
    have hreal : 5*(1/2 : ℝ)^k ≤ t^(-2 : ℝ) := by
      rw [half_pow_eq_exp,show (5 : ℝ) = Real.exp (Real.log 5) from (Real.exp_log (by norm_num)).symm,
        ← Real.exp_add,Real.rpow_def_of_pos ht₀]
      apply Real.exp_le_exp.mpr
      linarith only [hklog,hk',hlog,hp,Real.log_nonneg ht.le,
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    apply ((measure_mono hsub).trans (htail k)).trans
    have he := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num)] at he
    simpa only [ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using he
  have hI := moment_of_inverseSquare_tail μ (fun w => f w^p) (hf.pow_const p)
    (fun w => Real.rpow_nonneg (hpos w) _) hdist
  have hnorm : eLpNorm f (ENNReal.ofReal p) μ ≤ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp₀).ne'
      ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp₀.le]
    simp_rw [Real.enorm_of_nonneg (hpos _),ENNReal.ofReal_rpow_of_nonneg (hpos _) hp₀.le]
    exact (ENNReal.rpow_le_rpow hI (by positivity)).trans
      ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        ((div_le_one hp₀).mpr (by linarith))).trans_eq (ENNReal.rpow_one _))
  have he : F = R • f := by
    funext w
    change F w = R*(F w/R)
    field_simp
  rw [he,eLpNorm_const_smul,Real.enorm_of_nonneg hR.le]
  apply (mul_le_mul_right hnorm _).trans_eq
  rw [show 16*r*p = R*2 by dsimp [R]; ring,ENNReal.ofReal_mul hR.le]
  norm_num

/-- A geometric tail with the base-horizon exception yields the stated
linear growth in `p` when the coarse double moment from (1.3) is available. -/
theorem join_Lp_of_geometric_tail {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Ω → E) (hJ : Measurable J)
    {H r p : ℝ} (hH : 100 ≤ H) (hr : 0 < r) (hp : 2 ≤ p) (hpH : p ≤ 100*H^2)
    (htail : ∀ k : ℕ, μ {w | r*k < ‖J w‖} ≤ (1/2 : ℝ≥0∞)^k + 4*ENNReal.ofReal (Real.exp (-H^8)))
    (hrough : eLpNorm J (ENNReal.ofReal (2*p)) μ ≤ ENNReal.ofReal (r*Real.exp (4*H))) :
    eLpNorm J (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (17*r*p) := by
  have hp₀ : 0 < p := by linarith
  have hH₀ : 0 < H := by linarith
  let k := ⌊H^8⌋₊
  let B := {w | r*k < ‖J w‖}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hJ.norm
  let F := Bᶜ.indicator (fun w => ‖J w‖)
  have hf (w : Ω) : 0 ≤ F w := indicator_nonneg (fun _ _ => norm_nonneg _) w
  have hgeom (i : ℕ) : μ {w | r*i < F w} ≤ 5*(1/2 : ℝ≥0∞)^i := by
    by_cases hi : i ≤ k
    · have hsub : {w | r*i < F w} ⊆ {w | r*i < ‖J w‖} := by
        intro w hw
        have hle : F w ≤ ‖J w‖ := by by_cases h : w ∈ B <;> simp [F,h]
        exact lt_of_lt_of_le hw hle
      have hi' : (i : ℝ) ≤ H^8 := (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
      have hlog := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) (Nat.cast_nonneg i)
      have he : Real.exp (-H^8) ≤ (1/2 : ℝ)^i := by
        rw [half_pow_eq_exp]; exact Real.exp_le_exp.mpr (by linarith only [hi',hlog])
      have he' := ENNReal.ofReal_le_ofReal he
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)] at he'
      norm_num only [ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at he'
      apply ((measure_mono hsub).trans (htail i)).trans
      calc
        _ ≤ (1/2 : ℝ≥0∞)^i + 4*(1/2 : ℝ≥0∞)^i := by gcongr
        _ = _ := by ring
    · have hzero : {w | r*i < F w} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        by_cases hb : w ∈ B
        · have : r*i < 0 := by simpa [F,hb] using hw
          exact this.not_ge (by positivity)
        · have hcap : ‖J w‖ ≤ r*k := le_of_not_gt hb
          have hlt : r*i < ‖J w‖ := by simpa [F,hb] using hw
          exact hlt.not_ge (hcap.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_not_ge hi) hr.le))
      simp [hzero]
  have hgood := geometric_tail_Lp μ F (hJ.norm.indicator hB.compl) hf hr hp hgeom
  have hk : H^8 < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hpow : 4 ≤ H^8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hH 8
    linarith only [h]
  have hlog := mul_le_mul_of_nonneg_left
    (show (1/2 : ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg k)
  have hsmall : μ B ≤ ENNReal.ofReal (Real.exp (-H^8/8)) := by
    have hh : (1/2 : ℝ)^k ≤ Real.exp (-H^8/4) := by
      rw [half_pow_eq_exp]
      exact Real.exp_le_exp.mpr (by linarith only [hk,hpow,hlog])
    have he : Real.exp (-H^8) ≤ Real.exp (-H^8/4) := Real.exp_le_exp.mpr (by linarith)
    have hcost : 5*Real.exp (-H^8/4) ≤ Real.exp (-H^8/8) := by
      nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hH 8
      linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    apply (htail k).trans
    have hreal : (1/2 : ℝ)^k + 4*Real.exp (-H^8) ≤ Real.exp (-H^8/8) := by linarith only [hh,he,hcost]
    have ht := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)] at ht
    simpa only [ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using ht
  let G := B.indicator (fun w => ‖J w‖)
  have hbad : eLpNorm G (ENNReal.ofReal p) μ ≤ ENNReal.ofReal r := by
    rw [show G = B.indicator (fun w => ‖J w‖) from rfl,eLpNorm_indicator_eq_eLpNorm_restrict hB]
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict B)
      (ENNReal.ofReal_le_ofReal (show p ≤ 2*p by linarith)) hJ.norm.aestronglyMeasurable
    rw [Measure.restrict_apply_univ,ENNReal.toReal_ofReal hp₀.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*p),
      show 1/p-1/(2*p) = 1/(2*p) by field_simp; ring] at hcomp
    apply hcomp.trans
    have hnorm := (eLpNorm_restrict_le (fun w => ‖J w‖) (ENNReal.ofReal (2*p)) μ B).trans
      ((eLpNorm_norm J).le.trans hrough)
    apply (mul_le_mul' hnorm (ENNReal.rpow_le_rpow hsmall (by positivity))).trans
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc,← Real.exp_add]
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) hr.le).trans_eq (mul_one r)
    have hh := mul_le_mul_of_nonneg_right hpH hH₀.le
    have hbig : 6400*H^3 ≤ H^8 := by
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hH 5
      calc
        _ ≤ H^5 * H^3 := by gcongr; linarith only [h5]
        _ = _ := by ring
    field_simp [hp₀.ne']
    nlinarith only [hh,hbig]
  rw [← eLpNorm_norm J, show (fun w => ‖J w‖) = F+G by
    funext w; by_cases h : w ∈ B <;> simp [F,G,h]]
  apply (eLpNorm_add_le (hJ.norm.indicator hB.compl).aestronglyMeasurable
    (hJ.norm.indicator hB).aestronglyMeasurable ((ENNReal.one_le_ofReal).mpr (by linarith))).trans
  apply (add_le_add hgood hbad).trans
  rw [← ENNReal.ofReal_add (by positivity) hr.le]
  exact ENNReal.ofReal_le_ofReal (by
    linarith only [le_mul_of_one_le_right hr.le (by linarith : 1 ≤ p)])

end Capacity.Paper62
