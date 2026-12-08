import Paper62.AccumulatedClockBudget
import Paper62.CappedClock
import Paper62.BlockClockDeviation

/-! The accumulated clock on the physical exit records of Section 5. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Capacity.Paper62

theorem physical_clock_records_deviation {d n b k : ℕ} (hd : 0 < d) (np : 0 < n) (dn : d ≤ n)
    (bn : b ≤ n) (kn : k ≤ n) (kp : 0 < k) (large : 10^12 ≤ Real.log n)
    (ν : Measure (Path d)) [IsProbabilityMeasure ν] {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    {L : ℝ} (L₁ : 1 ≤ L) :
    let mean := ∫ Y, ‖Y b‖^2 ∂ν
    let T (w : Path d × BrownianTrajectory d) := (brownianBallExit (fun t (f : BrownianTrajectory d) => f t) ‖w.1 b‖ w.2).toReal
    (∫ w, T w ∂ν.prod Q) = mean →
    eLpNorm T 2 (ν.prod Q) ≤ ENNReal.ofReal (256*(8*b*unitVolumeRadius d*(b+4))^2) →
    (ν.prod Q) {w | L < T w} ≤ ENNReal.ofReal (101*Real.exp (-(Real.log n)^2/16000)) →
    let η := singleExitRecordLaw (ν.map (fun Y => Y b)) Q
    let H (s : SphereExitRecord d) := (s.2.1:ℝ)
    (k:ℝ)*|mean-∫ s, min (H s) L ∂η| ≤ (n:ℝ)⁻¹ ∧
      ∀ {Z : Type*} [MeasurableSpace Z] {M : Measure Z} {V : Z → Fin k → SphereExitRecord d},
      HasLaw V (Measure.pi (fun _ => η)) M →
      M {w | 25*L*Real.sqrt k*Real.log (2*(n:ℝ)) < clockDeviation (fun i => H (V w i)) mean} ≤
        ENNReal.ofReal (102*Real.exp (-(Real.log n)^2/32000)) := by
  intro mean T me rms one η H
  let := hQ.gaussian.isProbabilityMeasure
  let ξ := ν.map (fun Y => Y b)
  let ev := fun Y : Path d => Y b
  have mev : Measurable ev := measurable_pi_apply b
  let : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map mev.aemeasurable
  let record (w : Space d × BrownianTrajectory d) := sphereExitRecord ‖w.1‖ w.2
  have mr : Measurable record := (measurable_sphereExitStep.comp (measurable_fst.norm.prodMk measurable_snd)).fst
  let : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map mr.aemeasurable
  let push := record ∘ Prod.map ev (id (α:=BrownianTrajectory d))
  have mp : MeasurePreserving push (ν.prod Q) η :=
    (show MeasurePreserving record (ξ.prod Q) η from ⟨mr,rfl⟩).comp
      ((show MeasurePreserving ev ν ξ from ⟨mev,rfl⟩).prod (MeasurePreserving.id Q))
  have mh : Measurable H := NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_snd)
  have hmean : (∫ s, H s ∂η) = mean := (mp.hasLaw.integral_comp mh.aestronglyMeasurable).symm.trans me
  have bound : eLpNorm H 2 η ≤ ENNReal.ofReal (256*(8*b*unitVolumeRadius d*(b+4))^2) := by
    rw [← eLpNorm_comp_measurePreserving mh.aestronglyMeasurable mp]; exact rms
  have mem : MemLp H 2 η := ⟨mh.aestronglyMeasurable,bound.trans_lt ENNReal.ofReal_lt_top⟩
  have lawTail : η {s | L < H s} ≤ ENNReal.ofReal (101*Real.exp (-(Real.log n)^2/16000)) :=
    (mp.hasLaw.measure_eq (measurableSet_lt measurable_const mh)).symm.le.trans one
  have hL := zero_lt_one.trans_le L₁
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top lawTail
  rw [ENNReal.toReal_ofReal (by positivity)] at hr ht
  have zpos (s : SphereExitRecord d) : 0 ≤ H s := s.2.1.2
  have loss := clock_cap_bias H mh zpos mem hL.le
  have bias : (k:ℝ)*|(∫ s, H s ∂η)-∫ s, min (H s) L ∂η| ≤ (n:ℝ)⁻¹ := by
    apply (mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg k)).trans
    rw [← mul_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k)) (Real.sqrt_le_sqrt ht)
      (Real.sqrt_nonneg _) (by positivity)).trans (accumulated_clock_bias_budget hd np dn bn kn large)
  refine ⟨hmean ▸ bias,?_⟩
  intro Z _ M V hV
  let z := Real.log (2*(n:ℝ))
  have xz : Real.log n ≤ z := by dsimp [z]; rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr np.ne')]; linarith [Real.log_two_gt_d9]
  have z₁ : 2 ≤ z := by linarith
  have psize : 2*z ≤ z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr z₁) (show 0 ≤ z by linarith)]
  have lp := capped_clock_deviation_tail H mh zpos hL (p:=z^2) (by linarith) kp kn psize bias
  rw [hmean,Real.sqrt_sq (by linarith : 0 ≤ z)] at lp
  let D (w : Fin k → SphereExitRecord d) := clockDeviation (fun i => H (w i)) mean
  have md : Measurable D := (measurable_clockDeviation mean).comp
    (measurable_pi_lambda _ fun i => mh.comp (measurable_pi_apply i))
  have scale : Real.exp 1*(8*L*Real.sqrt k*z)+(n:ℝ)⁻¹ ≤ 25*L*Real.sqrt k*z := by
    have root : 1 ≤ Real.sqrt k := (Real.one_le_sqrt).mpr (by exact_mod_cast kp)
    have pay := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le L₁ root) (by linarith : 1 ≤ z)
    have np' : 1 ≤ (n:ℝ) := by exact_mod_cast np
    nlinarith only [mul_le_mul_of_nonneg_right (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
      (show 0 ≤ L*Real.sqrt k*z by positivity),pay,inv_le_one_of_one_le₀ np']
  change M {w | 25*L*Real.sqrt k*z < D (V w)} ≤ _
  rw [hV.measure_eq (measurableSet_lt measurable_const md)]
  apply (measure_mono (show {w | 25*L*Real.sqrt k*z < D w} ⊆
    {w | Real.exp 1*(8*L*Real.sqrt k*z)+(n:ℝ)⁻¹ < D w} from fun w bad => scale.trans_lt bad)).trans
  exact lp.trans ((add_le_add (mul_le_mul_right lawTail _) le_rfl).trans (accumulated_clock_failure_budget np kn large))

end Capacity.Paper62
