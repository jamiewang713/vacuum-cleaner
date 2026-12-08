import Paper62.InductionMaximalBlock
import Paper62.RandomRadiusClockTail

/-! The physical mean, second moment and upper tail for one block clock on p. 18. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal NNReal
namespace Capacity.Paper62

theorem ordinary_block_exit_moments {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (hc : Measurable cfg) (hd : 0 < d) {P : Measure Ξ} {B : ℝ≥0 → Ξ → Space d}
    (hB : StandardBrownianMotion B P) (b : ℕ) (hb : 0 < b) :
    let ν := poissonGreedyLaw μ cfg 0
    let T (z : Path d × Ξ) := (brownianBallExit B ‖z.1 b‖ z.2).toReal
    Integrable T (ν.prod P) ∧ (∫ z, T z ∂ν.prod P) = (∫ Y, ‖Y b‖^2 ∂ν) ∧
      eLpNorm T 2 (ν.prod P) ≤ ENNReal.ofReal (256*(8*b*unitVolumeRadius d*(b+4))^2) := by
  intro ν T
  let := hp.greedyLaw_isProbabilityMeasure (0:Space d)
  have sq : Integrable (fun Y : Path d => ‖Y b‖^2) ν := by
    apply (Draft928.UnitPoissonCountLaw.cleaner_second_displacement_integrable hp hc hd 0 b hb).congr
    filter_upwards [hp.greedyLaw_starts_ae (0:Space d)] with Y hy
    simp [hy]
  have clock := independent_radius_exit_clock hB hd (fun Y : Path d => ‖Y b‖) (measurable_pi_apply b).norm
    (fun _ => norm_nonneg _) sq
  refine ⟨clock.1,clock.2.1,?_⟩
  have run := intervalEndpoint_Lp hp hc hd 0 b b le_rfl (q:=4) (by norm_num)
  change eLpNorm ((fun Y : Path d => Y b) ∘ intervalPath cfg 0) _ _ ≤ _ at run
  rw [← eLpNorm_map_measure (measurable_pi_apply b).aestronglyMeasurable (measurable_intervalPath hc 0).aemeasurable,
    intervalPath_law hp hc hd 0] at run
  have power : ((b:ℝ)+4)^((d:ℝ)⁻¹) ≤ (b:ℝ)+4 := Real.rpow_le_self_of_one_le
    (by linarith [Nat.cast_nonneg (α:=ℝ) b]) (inv_le_one_of_one_le₀ (by exact_mod_cast hd))
  have rad := run.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left power (by positivity [unitVolumeRadius_pos d])))
  have bound := clock.2.2 2 (by norm_num)
  norm_num only [show (2:ℝ)*2=4 by norm_num,show (128:ℝ)*2=256 by norm_num,ENNReal.ofReal_ofNat,
    eLpNorm_norm] at bound
  norm_num only [ENNReal.ofReal_ofNat] at rad
  apply bound.trans
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤256),ENNReal.ofReal_pow (by positivity [unitVolumeRadius_pos d]),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (pow_le_pow_left' rad 2) _

/-- In the joint law of the independently drawn block radius and the Brownian
trajectory, one clock increment has its physical mean and the stated log-square tail. -/
theorem induction_block_exit_clock.{u,v} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      ∀ {Ξ : Type v} [MeasurableSpace Ξ] {P : Measure Ξ} {W : ℝ≥0 → Ξ → Space d}, StandardBrownianMotion W P →
      let ν := poissonGreedyLaw μ cfg 0
      let z := Real.log (2*(n:ℝ))
      let b : ℕ := 2^⌊(3/4)*(Real.log n/Real.log 2)⌋₊
      let S (w : Path d × Ξ) := (brownianBallExit W ‖w.1 b‖ w.2).toReal
      Integrable S (ν.prod P) ∧ (∫ w, S w ∂ν.prod P) = (∫ Y, ‖Y b‖^2 ∂ν) ∧
        eLpNorm S 2 (ν.prod P) ≤ ENNReal.ofReal (256*(8*b*unitVolumeRadius d*(b+4))^2) ∧
        (ν.prod P) {w | 160000*(d:ℝ)^4*b*z^9 < S w} ≤ ENNReal.ofReal (101*Real.exp (-(Real.log n)^2/16000)) := by
  obtain ⟨H,hH,blocks⟩ := induction_maximal_block.{u}
  refine ⟨H,hH,?_⟩
  intro h₁ hp₁ small α A B h hα sep hA hB hh gap
  filter_upwards [blocks h₁ hp₁ small α A B h hα sep hA hB hh gap,free_window_log_size hα 0 le_rfl,
    eventually_ge_atTop 1] with d maximal size hd
  intro n hn Ω _ μ _ cfg hp hc ε prior windows Ξ _ P W hW ν z b S
  let := hp.greedyLaw_isProbabilityMeasure (0:Space d)
  have moments := ordinary_block_exit_moments hp hc hd hW b (Nat.two_pow_pos _)
  refine ⟨moments.1,moments.2.1,moments.2.2,?_⟩
  let x := Real.log n
  have xl : 1000 ≤ x := by have h' := size n hn; dsimp only [x]; nlinarith only [h',Nat.cast_nonneg (α:=ℝ) d]
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hn)
  have xz : x ≤ z := by dsimp only [x,z]; rw [Real.log_mul (by norm_num) np.ne']; linarith [Real.log_two_gt_d9]
  have zp : 1 ≤ z := by linarith
  let r := 100*(d:ℝ)^2*Real.sqrt b*z^3
  let k := ⌈z^2⌉₊
  have ku : (k:ℝ) ≤ 2*z^2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg z)
    change (k:ℝ) < _ at this
    nlinarith only [this,zp,sq_nonneg (z-1)]
  have width : 8*r^2*k ≤ 160000*(d:ℝ)^4*b*z^9 := by
    have pow : 2*z^2 ≤ 2*z^3 := by nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr zp)]
    apply (mul_le_mul_of_nonneg_left (ku.trans pow) (show 0 ≤ 8*r^2 by positivity)).trans_eq
    dsimp only [r]
    simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg b)]
    ring
  let E := Real.exp (-x^2/16000)
  have geo : (1/2:ℝ≥0∞)^k ≤ ENNReal.ofReal E := by
    apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (show 0 ≤ E from (Real.exp_pos _).le)]
    simp only [ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; ring,
      ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have kl : z^2 ≤ (k:ℝ) := Nat.le_ceil _
    have sq := pow_le_pow_left₀ (show 0 ≤ x by linarith) xz 2
    nlinarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k),kl,sq,sq_nonneg x]
  have tail := random_radius_clock_tail (ν:=ν) hW hd (fun Y : Path d => ‖Y b‖) (measurable_pi_apply b).norm
    (fun _ => norm_nonneg _) r k
  have radius := (measure_mono (show {Y : Path d | r < ‖Y b‖} ⊆ pathExcursion b r from
    fun Y bad => ⟨b,le_rfl,bad⟩)).trans (maximal n hn hp hc prior windows)
  apply (measure_mono (show {w | 160000*(d:ℝ)^4*b*z^9 < S w} ⊆ {w | 8*r^2*k < S w} from
    fun w bad => width.trans_lt bad)).trans (tail.trans ((add_le_add radius geo).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  apply congrArg ENNReal.ofReal
  change 100*E + E = 101*E
  ring

end Capacity.Paper62
