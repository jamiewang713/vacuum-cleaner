import Paper62.InductionJoinTail
import Paper62.OrdinaryJoinMoment

/-! The endpoint second moment of the actual join above the base horizon. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem join_L2_of_log_square_tail {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d) (s a T : ℕ) (r : ℝ)
    (hr : 1 ≤ r) (large : 1000*((d:ℝ)+1) ≤ Real.log (a+T:ℕ))
    (tail : (Measure.infinitePi (fun _ : ℕ => μ)) {ω | r < ‖intervalJoin cfg s a T ω‖} ≤
      9*ENNReal.ofReal (Real.exp (-(Real.log (a+T:ℕ))^2/20))) :
    eLpNorm (intervalJoin cfg s a T) 2 (Measure.infinitePi (fun _ : ℕ => μ)) ≤ ENNReal.ofReal (2*r) := by
  let n := a+T
  let x := Real.log n
  let J := intervalJoin cfg s a T
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let bad := {ω | r < ‖J ω‖}
  have hi : 1000 ≤ x := by change 1000*((d:ℝ)+1) ≤ x at large; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have np : 0 < (n:ℝ) := by
    rcases Nat.eq_zero_or_pos n with z | p
    · norm_num [x,z] at hi
    · exact Nat.cast_pos.mpr p
  have ex : Real.exp x = n := Real.exp_log np
  have nx := Real.add_one_le_exp x
  rw [ex] at nx
  have n1 : 1 ≤ (n:ℝ) := by linarith
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ad := normalized_ball_radius_upper hd (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius hd 0)
  have rad : unitVolumeRadius d ≤ n := by
    change 1000*((d:ℝ)+1) ≤ x at large
    nlinarith only [ad,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d),sq_nonneg (Real.sqrt d-1),large,nx,d1]
  have me (k u : ℕ) : Measurable (intervalEndpoint cfg k u) :=
    (measurable_pi_apply u).comp (measurable_intervalPath hc k)
  have mJ : Measurable J := ((me s n).sub (me s a)).sub (me (s+a) T)
  have mb : MeasurableSet bad := measurableSet_lt measurable_const mJ.norm
  have component (k u : ℕ) (hu : u ≤ n) : eLpNorm (intervalEndpoint cfg k u) 4 P ≤ ENNReal.ofReal (40*(n:ℝ)^3) := by
    have bound := intervalEndpoint_Lp hp hc hd k u n hu (q:=4) (by norm_num)
    norm_num only [ENNReal.ofReal_ofNat] at bound
    apply bound.trans (ENNReal.ofReal_le_ofReal ?_)
    have pow := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ n+4) (inv_le_one_of_one_le₀ d1)
    rw [Real.rpow_one] at pow
    have z := mul_le_mul rad (pow.trans (show (n:ℝ)+4 ≤ 5*n by linarith))
      (Real.rpow_nonneg (by positivity) _) np.le
    nlinarith only [mul_le_mul_of_nonneg_left z np.le]
  have rough : eLpNorm J 4 P ≤ ENNReal.ofReal (Real.exp (4*x)) := by
    apply (eLpNorm_sub_le ((me s n).sub (me s a)).aestronglyMeasurable (me (s+a) T).aestronglyMeasurable (by norm_num)).trans
    apply (add_le_add ((eLpNorm_sub_le (me s n).aestronglyMeasurable (me s a).aestronglyMeasurable (by norm_num)).trans
      (add_le_add (component s n le_rfl) (component s a (by dsimp [n]; omega)))) (component (s+a) T (by dsimp [n]; omega))).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show 4*x=(4:ℕ)*x by norm_num,Real.exp_nat_mul,ex]
    nlinarith only [mul_le_mul_of_nonneg_right (show (120:ℝ) ≤ n by linarith) (pow_nonneg np.le 3)]
  have cost : P bad ≤ ENNReal.ofReal (Real.exp (-x^2/40)) := by
    apply tail.trans
    rw [← ENNReal.ofReal_ofNat (n:=9),← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have enough : 9 ≤ Real.exp (x^2/40) := by nlinarith [Real.add_one_le_exp (x^2/40),sq_nonneg (x-10)]
    apply (mul_le_mul_of_nonneg_right enough (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [x,n]; ring_nf; rfl)
  have rare : eLpNorm (bad.indicator J) 2 P ≤ 1 := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict mb]
    have comp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=P.restrict bad)
      (by norm_num : (2:ℝ≥0∞) ≤ 4) mJ.aestronglyMeasurable
    rw [Measure.restrict_apply_univ] at comp
    norm_num only [ENNReal.toReal_ofNat,show 1/(2:ℝ)-1/4=1/4 by norm_num] at comp
    apply comp.trans ((mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans rough)
      (ENNReal.rpow_le_rpow cost (by norm_num : (0:ℝ)≤1/4))).trans ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_mul,← Real.exp_add,ENNReal.ofReal_le_one,Real.exp_le_one_iff]
    nlinarith only [mul_nonneg (show 0 ≤ x-640 by linarith) (show 0 ≤ x by linarith)]
  have usual : eLpNorm (badᶜ.indicator J) 2 P ≤ ENNReal.ofReal r := by
    apply (eLpNorm_le_of_ae_bound (p:=2) (μ:=P) (C:=r) ?_).trans_eq (by simp [P])
    apply ae_of_all; intro ω
    by_cases fail : ω ∈ bad
    · rw [indicator_of_notMem (notMem_compl_iff.mpr fail),norm_zero]; linarith
    · rw [indicator_of_mem (mem_compl fail)]; exact le_of_not_gt fail
  have sum : J = badᶜ.indicator J + bad.indicator J := by
    funext ω; by_cases f : ω ∈ bad <;> simp [f]
  change eLpNorm J 2 P ≤ _
  rw [sum]
  apply (eLpNorm_add_le (mJ.indicator mb.compl).aestronglyMeasurable (mJ.indicator mb).aestronglyMeasurable (by norm_num)).trans
  apply (add_le_add usual rare).trans
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by linarith) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Both global joining conclusions of Proposition 5.1 under precisely the earlier
small-ball and protected core estimates used in their proof. -/
theorem induction_join_estimates.{u} {α A B h : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : 0 < h) (gap : 6*h < Real.log 1.02) :
    ∀ᶠ d : ℕ in atTop, ∀ (start a T : ℕ), baseHorizon α d < a+T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let n := a+T
      let ε := 1/(1000*((d:ℝ)+B+1))
      let δ := ε/(10*(d+1))
      let b := ⌊Real.sqrt n/30⌋₊
      let L := ⌈(b:ℝ)^ε⌉₊
      let s₀ := Real.exp (h*d)
      (∀ j ∈ Finset.Ioc (d^100) (min T (n-1)), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      (Real.exp (2*A*d) ≤ b → 100*b^2 < n →
        ∀ (o : Space d) (π : ProtectedPolicy d (ball o (4*(b:ℝ))) (Configuration d))
        (ν : Measure (Configuration d)) [IsProbabilityMeasure ν],
        (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2) ∈ failedCoreWindow o b s₀ δ L} ≤
          ENNReal.ofReal (Real.exp (-(Real.log b)^2))) →
      let P := Measure.infinitePi (fun _ : ℕ => μ)
      P {ω | ∃ j ≤ T, (n:ℝ)^(2*ε) < ‖intervalJoin cfg start a j ω‖} ≤
        9*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) ∧
      eLpNorm (intervalJoin cfg start a T) 2 P ≤ ENNReal.ofReal (2*(n:ℝ)^(2*ε)) := by
  filter_upwards [induction_maximal_join_tail.{u} hα hA hB hh gap,free_window_log_size hα 0 le_rfl,
    eventually_ge_atTop 1] with d result size hd
  intro start a T hn Ω _ μ _ cfg hp hc n ε δ b L s₀ h₁ h₂ P
  have tail := result start a T hn hp hc h₁ h₂
  refine ⟨tail,join_L2_of_log_square_tail hp hc hd start a T _ ?_ ?_ ((measure_mono ?_).trans tail)⟩
  · have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
    exact Real.one_le_rpow n1 (by dsimp [ε]; positivity)
  · simpa only [add_zero,mul_one] using size n hn
  · intro ω bad; exact ⟨T,le_rfl,bad⟩

end Capacity.Paper62
