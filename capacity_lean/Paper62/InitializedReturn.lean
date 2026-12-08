import Paper62.InductionReturn

/-! Closing the free return induction as long as all required core radii
remain in the already established protected base band. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace Capacity.Paper62

/-- H1 for the original walk through nine times the dyadic base. The core
index at each preceding horizon m is at most m/9. -/
theorem initialized_return_through_nine_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ h α B : ℝ, 0 < h → 6*h < Real.log 1.02 → 0 < α → 20*α < h₁ → 6*α < h/4 → 0 ≤ B →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      ∀ n : ℕ, d^100 ≤ n → n ≤ 9*baseHorizon α d →
        poissonGreedyLaw μ cfg 0 {Y | ‖Y n‖ ≤ (n:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((n:ℝ)^10)⁻¹) := by
  obtain ⟨A,H,hA,hH,core⟩ := base_h2.{u,0}
  obtain ⟨G,hG,base⟩ := ordinary_return_through_base.{u}
  obtain ⟨F,hF,step⟩ := induction_return.{u}
  refine ⟨min H (min G F),lt_min hH (lt_min hG hF),?_⟩
  intro h₁ h₁p small h α B hh gap hα sep tiny hB
  have small' := small.trans (min_le_right H (min G F))
  have hu : h ≤ 1/4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.02)]
  filter_upwards [core h₁ h₁p (small.trans (min_le_left ..)) h α hh hu hα sep tiny,
    base h₁ h₁p (small'.trans (min_le_left ..)) α hα sep,
    step h₁ h₁p (small'.trans (min_le_right ..)) α A B h hα sep (zero_le_one.trans hA) hB hh gap,
    eventually_ge_atTop 80] with d core base step hd
  intro Ω _ μ _ cfg hp hc n
  let N := baseHorizon α d
  let ε := 1/(1000*((d:ℝ)+B+1))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro low stop
    by_cases above : N < n
    · apply step n above hp hc
      · intro j hj
        obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hj
        have np : 0 < n := (Nat.zero_le _).trans_lt above
        exact ih j (by omega) lo.le (by omega)
      · intro m _ mn b size _ o π ν _
        have mN : m ≤ 9*N := mn.trans stop
        have hi : (m:ℝ) ≤ 9*N := by exact_mod_cast mN
        have floor : (b:ℝ) ≤ Real.sqrt m/30 := Nat.floor_le (by positivity)
        have len : 10*(b:ℝ) ≤ Real.sqrt N := by
          apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
          have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) b) floor 2
          nlinarith only [sq,hi,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)]
        have est := core o b size (by linarith : (b:ℝ) ≤ Real.sqrt N/10) hp hc π ν B hB
        have same : 1/(10*((d:ℝ)+B+1))/100 = ε := by
          rw [div_div]; apply congrArg (fun c : ℝ => 1/c); ring
        simpa only [same,failedCoreWindow,mem_ofPred_eq,ε] using est
    · have np : 0 < n := (pow_pos (by omega : 0 < d) 100).trans_le low
      have n1 : (1:ℝ) ≤ n := by exact_mod_cast np
      have d1 : (80:ℝ) ≤ d := by exact_mod_cast hd
      have rad := unitVolumeRadius_ge_sqrt_div_five (by omega : 0 < d)
      have root : (5:ℝ) ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
      have init := base hp n low (le_of_not_gt above) 0
      apply (measure_mono ?_).trans (init.trans (ENNReal.ofReal_le_ofReal ?_))
      · intro Y inside; apply mem_closedBall.mpr; rw [dist_zero_right]
        exact inside.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      · have pow := Real.rpow_le_rpow_of_exponent_le n1 (show -(d:ℝ)/8 ≤ -(10:ℝ) by linarith)
        simpa only [Real.rpow_neg (Nat.cast_nonneg n),show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast] using pow

end Capacity.Paper62
