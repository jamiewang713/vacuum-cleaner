import Paper62.OrdinaryJoinTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The finite-base maximal join used at the smaller horizons of the local comparison on p. 17. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem base_maximal_join.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ (s a T : ℕ), let n := a+T
      1 ≤ n → n ≤ baseHorizon α d →
      (Measure.infinitePi (fun _ : ℕ => μ)) {ω | ∃ j ≤ T, 26*unitVolumeRadius d*Real.log (2*(n:ℝ))^2 < ‖intervalJoin cfg s a j ω‖} ≤
        5*ENNReal.ofReal (Real.exp (-(Real.log (2*(n:ℝ)))^2)) := by
  obtain ⟨H,hH,base⟩ := ordinary_join_tail_through_base.{u}
  refine ⟨H,hH,?_⟩
  intro h₁ hp₁ hu α hα ha
  filter_upwards [base h₁ hp₁ hu α hα ha,eventually_ge_atTop 1] with d run hd
  intro Ω _ μ _ cfg hp hc s a T n h1 hn
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let y := Real.log (2*(n:ℝ))
  let z := Real.log (4*(baseHorizon α d:ℝ))
  let k := ⌈8*y^2⌉₊
  let rad := unitVolumeRadius d
  have rpos : 0 < rad := unitVolumeRadius_pos d
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have nN : (n:ℝ) ≤ baseHorizon α d := by exact_mod_cast hn
  have ylo : 1/2 ≤ y := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ 2*(n:ℝ)))
    linarith [Real.log_two_gt_d9]
  have ey : Real.exp y = 2*n := Real.exp_log (by linarith)
  have yz : y ≤ z := Real.log_le_log (by positivity) (by linarith)
  have zlo : 2 ≤ z := by
    have lower := (baseHorizon_spec α d).1.1.2
    have four : (2:ℝ) ≤ baseHorizon α d := by
      have e := Real.one_le_exp (mul_nonneg hα.le (Nat.cast_nonneg d))
      nlinarith only [Real.add_one_le_exp (Real.exp (α*d)),e,lower]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have e2 := Real.exp_one_lt_d9
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le e2.le 2,four]
  have sq : 1/4 ≤ y^2 := by nlinarith [sq_nonneg (y-1/2)]
  have upper : (k:ℝ) ≤ 12*y^2 := by
    have c := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*y^2)
    change (k:ℝ) < _ at c; linarith
  have threshold : 2*(1.05*rad)*k ≤ 26*rad*y^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left upper rpos.le,mul_nonneg rpos.le (sq_nonneg y)]
  have expSmall : (1/2:ℝ)^k ≤ Real.exp (-4*y^2) := by
    have base' : (1/2:ℝ)^k = Real.exp (-(k:ℝ)*Real.log 2) := by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num)]; simp
    rw [base']; apply Real.exp_le_exp.mpr
    have count := Nat.le_ceil (8*y^2)
    change _ ≤ (k:ℝ) at count
    nlinarith only [count,mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg k)]
  have delta : Real.exp (-z^8) ≤ Real.exp (-4*y^2) := by
    apply Real.exp_le_exp.mpr
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) zlo 6
    have q := pow_le_pow_left₀ (by linarith : 0 ≤ y) yz 2
    nlinarith only [mul_le_mul_of_nonneg_right (show 4 ≤ z^6 by linarith only [p]) (sq_nonneg z),q]
  let E (j : ℕ) := {ω | 26*rad*y^2 < ‖intervalJoin cfg s a j ω‖}
  have each (j : ℕ) (hj : j ∈ Finset.range (T+1)) : P (E j) ≤ 5*ENNReal.ofReal (Real.exp (-4*y^2)) := by
    have le := Finset.mem_range.mp hj
    apply (measure_mono (fun ω h => threshold.trans_lt h)).trans ((run hp hc s a j (by dsimp [n] at hn; omega) k).trans ?_)
    have small := ENNReal.ofReal_le_ofReal expSmall
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at small
    apply (add_le_add small (mul_le_mul_right (ENNReal.ofReal_le_ofReal delta) 4)).trans
    exact le_of_eq (by ring)
  have sub : {ω | ∃ j ≤ T, 26*rad*y^2 < ‖intervalJoin cfg s a j ω‖} ⊆ ⋃ j ∈ Finset.range (T+1), E j := by
    rintro ω ⟨j,hj,bad⟩; exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),bad⟩
  apply (measure_mono sub).trans ((measure_biUnion_finset_le (μ:=P) _ _).trans ((Finset.sum_le_sum each).trans ?_))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat (n:=5),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have ct : ((T+1:ℕ):ℝ) ≤ Real.exp y := by
    rw [ey,Nat.cast_add,Nat.cast_one]
    have t : (T:ℝ) ≤ n := by exact_mod_cast (show T ≤ n by dsimp [n]; omega)
    linarith
  apply (mul_le_mul_of_nonneg_right ct (by positivity)).trans
  rw [show Real.exp y*(5*Real.exp (-4*y^2))=5*(Real.exp y*Real.exp (-4*y^2)) by ring,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  nlinarith only [mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ 3*y-1 by linarith)]

end Capacity.Paper62
