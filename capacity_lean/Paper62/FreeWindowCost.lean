import Paper62.FreeWindowScales
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Absolute logarithmic-square decay after summing over deterministic cores. -/
noncomputable section
open MeasureTheory Metric
open scoped ENNReal
namespace Capacity.Paper62

theorem free_window_exception_cost {d n : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 1 ≤ b)
    (big : 1000*((d:ℝ)+1) ≤ Real.log n) (logb : 0.4*Real.log n ≤ Real.log b) :
    let R := (n:ℝ)*(unitVolumeRadius d*(2*((2*n:ℕ):ℝ))^((d:ℝ)⁻¹))
    ENNReal.ofReal (Real.exp (-((1-Real.log 2)*((2*n:ℕ):ℝ)))) +
      ENNReal.ofReal ((1+2*R/b)^d)*ENNReal.ofReal (Real.exp (-(Real.log b)^2)) ≤
      2*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) := by
  intro R
  let x := Real.log n
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have xp : 1000 ≤ x := by dsimp [x]; linarith
  have nz : 0 < n := by
    by_contra! hz
    have eq : n = 0 := by omega
    norm_num [x,eq] at xp
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast nz
  have ex : Real.exp x = n := Real.exp_log (Nat.cast_pos.mpr nz)
  have dx : 1000*((d:ℝ)+1) ≤ x := big
  have dn : (d:ℝ) ≤ n := by linarith only [dx,ex,Real.add_one_le_exp x,d1]
  have a := normalized_ball_radius_upper (by omega : 0 < d) (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius (by omega : 0 < d) 0)
  have root : Real.sqrt d ≤ d := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d),sq_nonneg (Real.sqrt d-1)]
  have radius : R ≤ 4*(n:ℝ)^3 := by
    have e := Real.rpow_le_self_of_one_le (show 1 ≤ 4*(n:ℝ) by linarith) (inv_le_one_of_one_le₀ d1)
    have prod := mul_le_mul (show unitVolumeRadius d ≤ n by linarith) e
      (Real.rpow_nonneg (by positivity : 0 ≤ 4*(n:ℝ)) ((d:ℝ)⁻¹)) (Nat.cast_nonneg (α:=ℝ) n)
    dsimp [R]
    push_cast
    rw [show 2*(2*(n:ℝ))=4*n by ring]
    nlinarith only [mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg (α:=ℝ) n)]
  have Rp : 0 ≤ R := by dsimp [R]; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (unitVolumeRadius_pos d).le (Real.rpow_nonneg (by positivity) _))
  have cover : 1+2*R/b ≤ Real.exp (4*x) := by
    have frac := div_le_self (show 0 ≤ 2*R by positivity) hb
    have nine : (9:ℝ) ≤ n := by linarith only [ex,Real.add_one_le_exp x,xp]
    have cub := one_le_pow₀ np (n:=3)
    have e4 : Real.exp (4*x) = (n:ℝ)^4 := by rw [← ex]; exact Real.exp_nat_mul x 4
    rw [e4]
    nlinarith only [frac,radius,cub,mul_le_mul_of_nonneg_right nine (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3)]
  have cost := pow_le_pow_left₀ (show 0 ≤ 1+2*R/b by positivity) cover d
  rw [← Real.exp_nat_mul] at cost
  have lsq := pow_le_pow_left₀ (show 0 ≤ 0.4*x by linarith) logb 2
  have net : ((1+2*R/b)^d)*Real.exp (-(Real.log b)^2) ≤ Real.exp (-x^2/20) := by
    apply (mul_le_mul_of_nonneg_right cost (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [lsq,mul_le_mul_of_nonneg_right dx (show 0 ≤ x by linarith),xp]
  have ga : Real.exp (-((1-Real.log 2)*((2*n:ℕ):ℝ))) ≤ Real.exp (-x^2/20) := by
    apply Real.exp_le_exp.mpr
    have sq := Real.pow_div_factorial_le_exp x (by linarith) 2
    norm_num [ex] at sq
    push_cast
    nlinarith only [sq,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n),np]
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact (add_le_add (ENNReal.ofReal_le_ofReal ga) (ENNReal.ofReal_le_ofReal net)).trans_eq (two_mul _).symm

end Capacity.Paper62
