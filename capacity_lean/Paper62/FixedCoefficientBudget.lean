import Paper62.FixedGridBudget

/-! Replacing the rounded-block diffusion coefficient at a deterministic horizon. -/
noncomputable section
namespace Capacity.Paper62

theorem fixed_coefficient_budget {n : ℕ} (np : 0 < n) (big : 10^12 ≤ Real.log n) :
    let x := Real.log n
    let z := Real.log (2*(n:ℝ))
    let b : ℕ := 2^⌊(3/4)*(x/Real.log 2)⌋₊
    0.7*x ≤ Real.log b ∧ ∀ {a : ℝ}, a ≤ 1/500 →
      (n:ℝ)^(0.45:ℝ)+16*(b:ℝ)^(a-1/2)*(Real.exp 1*(64*Real.sqrt (n*z^2))) ≤ (n:ℝ)^(0.46:ℝ) := by
  intro x z b
  have xl : 10^12 ≤ x := big
  have xp : 0 ≤ x := by linarith
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have bp : 0 < (b:ℝ) := by dsimp [b]; positivity
  have l2 := Real.log_two_lt_d9
  have zlog : z=Real.log 2+x := Real.log_mul (by norm_num) npos.ne'
  have zpos : 0 ≤ z := by linarith [Real.log_two_gt_d9]
  have zx : z ≤ 2*x := by linarith
  have logb : 0.7*x ≤ Real.log b := by
    have h := (Real.le_log_iff_exp_le (by positivity : 0 < 2*(b:ℝ))).mpr (fixed_grid_geometry np).2.1
    rw [Real.log_mul (by norm_num) bp.ne'] at h
    change 0.75*x ≤ _ at h
    linarith
  refine ⟨logb,?_⟩
  intro a ha
  have bs : (b:ℝ)^(a-1/2) ≤ Real.exp (-0.2*x) := by
    rw [Real.rpow_def_of_pos bp]
    apply Real.exp_le_exp.mpr
    nlinarith only [logb,xp,mul_le_mul_of_nonneg_left (show a-1/2 ≤ -(1/3:ℝ) by linarith) (show 0 ≤ Real.log b by linarith)]
  have root : Real.sqrt (n*z^2) ≤ Real.exp (0.5*x)*(2*x) := by
    rw [Real.sqrt_mul npos.le,Real.sqrt_sq zpos,Real.sqrt_eq_rpow,Real.rpow_def_of_pos npos]
    change Real.exp (x*(1/2))*z ≤ _
    rw [show x*(1/2)=0.5*x by ring]
    exact mul_le_mul_of_nonneg_left zx (Real.exp_pos _).le
  have e1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have small : 6144*x ≤ Real.exp (0.15*x) := by
    have series := Real.pow_div_factorial_le_exp (0.15*x) (by positivity) 2
    norm_num at series
    nlinarith only [series,mul_nonneg xp (show 0 ≤ x-10^9 by linarith)]
  have cost : 16*(b:ℝ)^(a-1/2)*(Real.exp 1*(64*Real.sqrt (n*z^2))) ≤ Real.exp (0.45*x) := by
    calc
      _ ≤ 16*Real.exp (-0.2*x)*(3*(64*(Real.exp (0.5*x)*(2*x)))) := by gcongr
      _ = (6144*x)*(Real.exp (-0.2*x)*Real.exp (0.5*x)) := by ring
      _ ≤ Real.exp (0.15*x)*(Real.exp (-0.2*x)*Real.exp (0.5*x)) := mul_le_mul_of_nonneg_right small (by positivity)
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have gain : 2 ≤ Real.exp (0.01*x) := by linarith only [xl,Real.add_one_le_exp (0.01*x)]
  rw [Real.rpow_def_of_pos npos (0.45:ℝ),Real.rpow_def_of_pos npos (0.46:ℝ)]
  change Real.exp (x*0.45)+_ ≤ Real.exp (x*0.46)
  rw [mul_comm x (0.45:ℝ)]
  apply (add_le_add le_rfl cost).trans
  calc
    _ = 2*Real.exp (0.45*x) := by ring
    _ ≤ Real.exp (0.01*x)*Real.exp (0.45*x) := mul_le_mul_of_nonneg_right gain (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Capacity.Paper62
