import Paper62.InductionScales
import Paper62.Exploration

/-! The floor, spending budget, and large-radius cutoff of the free-window argument. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem free_window_log_size {α : ℝ} (hα : 0 < α) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n → 1000*(1+A)*((d:ℝ)+1) ≤ Real.log n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4000*(1+A)/α^2),
    eventually_ge_atTop 1] with d hd d₁
  intro n hn
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast d₁
  have factor := (div_le_iff₀ (sq_pos_of_pos hα)).mp hd
  have grow := Real.pow_div_factorial_le_exp (α*d) (by positivity) 2
  norm_num at grow
  have e := (baseHorizon_spec α d).1.1.2.trans (Nat.cast_lt.mpr hn)
  have np := (Real.exp_pos _).trans e
  apply le_trans _ ((Real.le_log_iff_exp_le np).mpr e.le)
  nlinarith only [grow,mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg (α:=ℝ) d),
    mul_nonneg (show 0 ≤ 1+A by linarith) (show 0 ≤ (d:ℝ)-1 by linarith)]

theorem free_window_scales {d n : ℕ} (hd : 1 ≤ d) {A : ℝ} (hA : 0 ≤ A)
    (size : 1000*(1+A)*((d:ℝ)+1) ≤ Real.log n) :
    let b := ⌊Real.sqrt n/30⌋₊
    1 ≤ (b:ℝ) ∧ 100*b^2 < n ∧ Real.exp (2*A*d) ≤ b ∧
    0.4*Real.log n ≤ Real.log b ∧ 2*n ≤ ⌈(b:ℝ)^2*(Real.log b)^3⌉₊ ∧
    (2*(n:ℝ))*2^d*(4*n+1)+2*n ≤ (b:ℝ)^6 ∧
    ∀ ε : ℝ, ε ≤ 1 → ⌈(b:ℝ)^ε⌉₊ ≤ n := by
  intro b
  let x := Real.log n
  have dx : 1000*((d:ℝ)+1) ≤ x := by dsimp [x]; nlinarith [mul_nonneg hA (Nat.cast_nonneg (α:=ℝ) d)]
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have xp : 1000 ≤ x := by linarith
  have npos : 0 < n := by
    by_contra! hz
    have eq : n = 0 := by omega
    norm_num [x,eq] at xp
  have ex : Real.exp x = n := Real.exp_log (Nat.cast_pos.mpr npos)
  have root : Real.exp (x/2) = Real.sqrt n := by
    have sq : (Real.exp (x/2))^2 = n := by
      rw [← Real.exp_nat_mul,show (2:ℕ)*(x/2)=x by push_cast; ring,ex]
    exact (Real.sqrt_sq (Real.exp_pos _).le).symm.trans (congrArg Real.sqrt sq)
  have fl := Nat.lt_floor_add_one (Real.sqrt n/30)
  change Real.sqrt n/30 < (b:ℝ)+1 at fl
  have fu : (b:ℝ) ≤ Real.sqrt n/30 := Nat.floor_le (by positivity)
  have sep : 60 ≤ Real.exp (x/10) := by linarith [Real.add_one_le_exp (x/10)]
  have h := mul_le_mul_of_nonneg_left sep (Real.exp_pos (0.4*x)).le
  rw [← Real.exp_add,show 0.4*x+x/10=x/2 by ring,root] at h
  have eb : Real.exp (0.4*x) ≤ b := by linarith [Real.add_one_le_exp (0.4*x)]
  have one : 1 ≤ (b:ℝ) := by linarith [Real.add_one_le_exp (0.4*x)]
  have logb := (Real.le_log_iff_exp_le (by linarith : 0 < (b:ℝ))).mpr eb
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have loSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt n ≤ 60*(b:ℝ) by linarith) 2
  have hiSq := pow_le_pow_left₀ (show 0 ≤ 30*(b:ℝ) by positivity) (show 30*(b:ℝ) ≤ Real.sqrt n by linarith) 2
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast npos
  refine ⟨one,?_,?_,logb,?_,?_,?_⟩
  · exact_mod_cast (show 100*(b:ℝ)^2 < n by nlinarith only [sq,hiSq,one,sq_nonneg ((b:ℝ)-1)])
  · apply (Real.exp_le_exp.mpr ?_).trans eb
    change _ ≤ 0.4*Real.log n
    nlinarith only [size,hA,Nat.cast_nonneg (α:=ℝ) d,mul_nonneg hA (Nat.cast_nonneg (α:=ℝ) d)]
  · have cube := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) (show 20 ≤ Real.log b by linarith) 3
    norm_num at cube
    have budget : 2*(n:ℝ) ≤ (b:ℝ)^2*(Real.log b)^3 := by
      nlinarith only [loSq,sq,mul_le_mul_of_nonneg_left cube (sq_nonneg (b:ℝ))]
    exact_mod_cast budget.trans (Nat.le_ceil _)
  · have two : (2:ℝ)^d ≤ Real.exp d := by
      rw [← mul_one (d:ℝ),Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    have cost : 12*(2:ℝ)^d ≤ Real.exp (0.4*x) := by
      have e12 : 12 ≤ Real.exp 12 := by linarith [Real.add_one_le_exp 12]
      calc
        _ ≤ Real.exp 12 * Real.exp d := mul_le_mul e12 two (by positivity) (Real.exp_pos _).le
        _ = _ := (Real.exp_add ..).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have last := pow_le_pow_left₀ (Real.exp_pos _).le eb 6
    rw [← Real.exp_nat_mul] at last
    have rhs : (n:ℝ)^2*Real.exp (0.4*x) ≤ (b:ℝ)^6 := by
      rw [← ex,← Real.exp_nat_mul,← Real.exp_add]
      rw [show (2:ℕ)*x+0.4*x=(6:ℕ)*(0.4*x) by push_cast; ring]
      exact last
    have p1 : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
    have pn := mul_le_mul_of_nonneg_right p1 (Nat.cast_nonneg (α:=ℝ) n)
    have sn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0 ≤ (n:ℝ)-1 by linarith)
    apply le_trans _ rhs
    nlinarith only [mul_le_mul_of_nonneg_left cost (sq_nonneg (n:ℝ)),pn,
      mul_nonneg sn (show 0 ≤ (2:ℝ)^d by positivity)]
  · intro ε hε
    apply Nat.ceil_le.mpr
    apply (Real.rpow_le_rpow_of_exponent_le one hε).trans
    rw [Real.rpow_one]
    nlinarith only [fu,sq,np,sq_nonneg (Real.sqrt n-1)]

end Capacity.Paper62
