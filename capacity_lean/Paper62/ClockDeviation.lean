import Paper62.FiniteMaximumMoment
import Paper62.HilbertSumMoment
import Paper62.SuccessiveSphereExits
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! Maximal fluctuations of the accumulated independent holding times. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Capacity.Paper62

private theorem count_before {k j : ℕ} (hj : j ≤ k) :
    (Finset.univ.filter (fun i : Fin k => i.val < j)).card = j := by
  rcases hj.eq_or_lt with rfl | h
  · simp
  · have he : Finset.univ.filter (fun i : Fin k => i.val < j) = Finset.Iio (⟨j,h⟩ : Fin k) := by
      ext i
      simp [Fin.lt_def]
    rw [he,Fin.card_Iio]

/-- Maximum of the absolute difference between the actual partial clock
and the deterministic clock j times the mean holding time. -/
def clockDeviation {k : ℕ} (v : Fin k → ℝ) (a : ℝ) :=
  (Finset.range (k+1)).sup' Finset.nonempty_range_add_one (fun j => ‖exitPrefixSum v j-(j : ℝ)*a‖)

theorem measurable_clockDeviation {k : ℕ} (a : ℝ) : Measurable (fun v : Fin k → ℝ => clockDeviation v a) := by
  have hm (j : ℕ) : Measurable (fun v : Fin k → ℝ => ‖exitPrefixSum v j-(j : ℝ)*a‖) := by
    have h := Finset.measurable_sum (Finset.univ : Finset (Fin k)) (fun i _ =>
      show Measurable (fun v : Fin k → ℝ => if i.val < j then v i else 0) from by
        split_ifs <;> first | exact measurable_pi_apply _ | exact measurable_const)
    exact (h.sub measurable_const).norm
  have h := Finset.measurable_sup' (s := Finset.range (k+1)) Finset.nonempty_range_add_one
    (f := fun j (v : Fin k → ℝ) => ‖exitPrefixSum v j-(j : ℝ)*a‖) (fun j _ => hm j)
  change Measurable (fun v => ((Finset.range (k+1)).sup' Finset.nonempty_range_add_one
    (fun j (w : Fin k → ℝ) => ‖exitPrefixSum w j-(j : ℝ)*a‖)) v) at h
  simpa only [Finset.sup'_apply,clockDeviation] using h

/-- The maximum through k observations costs at most 8 R sqrt(k p)
when the holding time has Lp norm at most R. -/
theorem iid_clock_deviation_Lp {S : Type*} [MeasurableSpace S] {η : Measure S} [IsProbabilityMeasure η]
    (H : S → ℝ) (hm : Measurable H) {p R : ℝ} (hp : 2 ≤ p) (hR : 0 ≤ R)
    (hb : eLpNorm H (.ofReal p) η ≤ .ofReal R) {k m : ℕ} (hm₁ : 1 ≤ m) (hk : k ≤ m)
    (hlog : 2*Real.log (2*m) ≤ p) :
    eLpNorm (fun w : Fin k → S => clockDeviation (fun i => H (w i)) (∫ x, H x ∂η))
      (.ofReal p) (Measure.pi fun _ => η) ≤ .ofReal (8*R*Real.sqrt k*Real.sqrt p) := by
  classical
  let q := ENNReal.ofReal p
  let P := Measure.pi (fun _ : Fin k => η)
  let a := ∫ x, H x ∂η
  have hp₀ : 0 < p := by linarith
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by linarith)
  have hmem : MemLp H q η := ⟨hm.aestronglyMeasurable,hb.trans_lt ENNReal.ofReal_lt_top⟩
  have hreal : lpNorm H q η ≤ R := by
    rw [← toReal_eLpNorm hmem.1]
    simpa only [ENNReal.toReal_ofReal hR] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have ha : ‖a‖ ≤ R := by
    have h := ENNReal.toReal_mono hmem.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hq hmem.1)
    rw [toReal_eLpNorm hmem.1,toReal_eLpNorm hmem.1,lpNorm_one_eq_integral_norm hmem.1] at h
    exact (norm_integral_le_integral_norm _).trans (h.trans hreal)
  let U (i : Fin k) (w : Fin k → S) := H (w i)-a
  have hU (i : Fin k) : Measurable (U i) := (hm.comp (measurable_pi_apply i)).sub measurable_const
  have hpI (i : Fin k) : MeasurePreserving (fun w : Fin k → S => w i) P η := measurePreserving_eval _ i
  have hu (i : Fin k) : MemLp (U i) q P := (hmem.comp_measurePreserving (hpI i)).sub (memLp_const a)
  have hcent (i : Fin k) : ∫ w, U i w ∂P = 0 := by
    have hh : Integrable (fun w : Fin k → S => H (w i)) P := (hmem.comp_measurePreserving (hpI i)).integrable hq
    change (∫ w, H (w i)-a ∂P) = 0
    rw [integral_sub hh (integrable_const _),integral_const]
    have he : (∫ w, H (w i) ∂P) = a := (hpI i).hasLaw.integral_comp hm.aestronglyMeasurable
    simp [he]
  have hur (i : Fin k) : lpNorm (U i) q P ≤ 2*R := by
    have he : lpNorm (fun w : Fin k → S => H (w i)) q P = lpNorm H q η := by
      have hi : AEStronglyMeasurable (fun w : Fin k → S => H (w i)) P := (hm.comp (hpI i).measurable).aestronglyMeasurable
      rw [← toReal_eLpNorm hi,
        ← toReal_eLpNorm hmem.1]
      exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hmem.1 (hpI i))
    have hs := lpNorm_sub_le (g := fun _ : Fin k → S => a) (hmem.comp_measurePreserving (hpI i)) hq
    change lpNorm (U i) q P ≤ lpNorm (fun w => H (w i)) q P + lpNorm (fun _ => a) q P at hs
    have hconst : lpNorm (fun _ : Fin k → S => a) q P = ‖a‖ := by
      rw [lpNorm_const (ne_of_gt (zero_lt_one.trans_le hq)) (NeZero.ne P)]
      simp
    rw [he,hconst] at hs
    linarith only [hs,hreal,ha]
  have hind : iIndepFun U P := iIndepFun_pi (μ := fun _ : Fin k => η)
    (X := fun _ x => H x-a) (fun _ => (hm.sub measurable_const).aemeasurable)
  let F (j : ℕ) (w : Fin k → S) := exitPrefixSum (fun i => H (w i)) j - (j : ℝ)*a
  have hF (j : ℕ) : Measurable (F j) := by
    apply Measurable.sub _ measurable_const
    apply Finset.measurable_sum
    intro i _
    split_ifs <;> first | exact hm.comp (measurable_pi_apply i) | exact measurable_const
  let K := 4*R*Real.sqrt k*Real.sqrt p
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbound (j : ℕ) (hj : j ∈ Finset.range (k+1)) : eLpNorm (F j) q P ≤ .ofReal K := by
    let s := Finset.univ.filter (fun i : Fin k => i.val < j)
    have hc : s.card = j := count_before (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have he : F j = ∑ i ∈ s, U i := by
      funext w
      simp only [Finset.sum_apply,U,Finset.sum_sub_distrib,Finset.sum_const,hc,nsmul_eq_mul,F]
      simp only [s,Finset.sum_filter,exitPrefixSum]
    have hsum := independent_hilbert_sum_Lp hp hind hU s (fun i _ => hu i) (fun i _ => hcent i)
    have hs : (∑ i ∈ s, lpNorm (U i) q P ^ 2) ≤ (k : ℝ)*(2*R)^2 := by
      calc
        _ ≤ ∑ _i ∈ s, (2*R)^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ lpNorm_nonneg (hur i) 2
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,hc]
          gcongr
          exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hM : MemLp (∑ i ∈ s, U i) q P := memLp_finsetSum' s fun i _ => hu i
    rw [he,← ofReal_lpNorm hM]
    apply ENNReal.ofReal_le_ofReal
    apply hsum.trans
    change 2*Real.sqrt p*Real.sqrt (∑ i ∈ s, lpNorm (U i) q P ^ 2) ≤ K
    grw [hs,Real.sqrt_mul (Nat.cast_nonneg k),Real.sqrt_sq (by positivity : 0 ≤ 2*R)]
    exact le_of_eq (by dsimp only [K]; ring)
  apply (finite_maximum_Lp (Finset.range (k+1)) Finset.nonempty_range_add_one F
    (fun j _ => hF j) hK hp₀ hbound).trans
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.card_range]
  apply (mul_le_mul_of_nonneg_left (finite_maximum_factor hm₁ (by omega : k+1 ≤ 2*m) hp₀ hlog) hK).trans_eq
  dsimp only [K]
  ring

/-- Converting a positive Lp scale to a tail at e times that scale. -/
theorem exp_tail_of_Lp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {f : Ω → E} (hf : AEStronglyMeasurable f μ) {p R : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hb : eLpNorm f (.ofReal p) μ ≤ .ofReal R) :
    μ {w | Real.exp 1*R < ‖f w‖} ≤ ENNReal.ofReal (Real.exp (-p)) := by
  let ε := ENNReal.ofReal (Real.exp 1*R)
  have he : 0 < Real.exp 1*R := mul_pos (Real.exp_pos _) hR
  have hc := meas_ge_le_mul_pow_eLpNorm_enorm μ (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf (ε := ε) (ENNReal.ofReal_ne_zero_iff.mpr he) (fun h => (ENNReal.ofReal_ne_top h).elim)
  rw [ENNReal.toReal_ofReal hp.le] at hc
  apply (measure_mono (show {w | Real.exp 1*R < ‖f w‖} ⊆ {w | ε ≤ ‖f w‖ₑ} from fun w hw =>
    (ENNReal.ofReal_le_ofReal hw.le).trans_eq (by simp))).trans
  apply hc.trans
  calc
    _ ≤ ε⁻¹^p * (ENNReal.ofReal R)^p := mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hb hp.le) bot_le
    _ = (ε⁻¹ * ENNReal.ofReal R)^p := (ENNReal.mul_rpow_of_nonneg _ _ hp.le).symm
    _ = _ := by
      have hi : ε⁻¹ * ENNReal.ofReal R = .ofReal (Real.exp (-1)) := by
        rw [show ε = ENNReal.ofReal (Real.exp 1*R) from rfl,← ENNReal.ofReal_inv_of_pos he,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr he.le),Real.exp_neg]
        congr 1
        field_simp
      rw [hi,ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le,← Real.exp_mul,neg_one_mul]

end Capacity.Paper62
