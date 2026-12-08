import Paper62.SparseOccupation
import Paper62.SparseHit

/-! Absorption of the retry threshold at the exponents fixed in (3.1). -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem retry_threshold_le_join_scale {α B h : ℝ} (hα : 0 < α) (hB : 0 ≤ B) (hh : h ≤ 1) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
      let ε := 1/(1000*((d:ℝ)+B+1))
      let δ := ε/(10*(d+1))
      let b := ⌊Real.sqrt n/30⌋₊
      let L := ⌈(b:ℝ)^ε⌉₊
      let K := ⌈(Real.log n)^2⌉₊
      2*(4*max (Real.exp (h*d)) (⌈(b:ℝ)^δ⌉₊:ℝ))*((K:ℝ)+1)*((L:ℝ)+1) ≤ (n:ℝ)^(2*ε) := by
  filter_upwards [eventually_scaled_polynomial_le (b:=Real.exp α) (Real.one_lt_exp_iff.mpr hα)
    (K:=10000*(1000*(B+2))^3) (by positivity) 3,eventually_ge_atTop 1] with d grow hd
  intro n hn ε δ b L K
  let q := 1000*((d:ℝ)+B+1)
  let x := Real.log n
  let v := x/(2*q)
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have q1 : 1 ≤ q := by dsimp [q]; linarith
  have qp : 0 < q := by linarith
  have qd : (d:ℝ) ≤ q := by dsimp [q]; linarith
  have qmax : q ≤ 1000*(B+2)*d := by
    dsimp [q]; nlinarith [mul_nonneg hB (sub_nonneg.mpr d1)]
  have above := (baseHorizon_spec α d).1.1.2.trans (Nat.cast_lt.mpr hn)
  have np := (Real.exp_pos _).trans above
  have logn : Real.exp (α*d) ≤ x := (Real.le_log_iff_exp_le np).mpr above.le
  have lower : 10000*q^3 ≤ x := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ qp.le qmax 3) (by norm_num : (0:ℝ) ≤ 10000))
    rw [mul_pow,← mul_assoc]
    apply grow.trans
    simpa only [← Real.exp_nat_mul,mul_comm (d:ℝ) α] using logn
  have xv : v*(2*q)=x := div_mul_cancel₀ _ (by positivity)
  have big : 5000*q^2 ≤ v := (le_div_iff₀ (by positivity : 0 < 2*q)).mpr (by nlinarith only [lower])
  have qsq : 1 ≤ q^2 := one_le_pow₀ q1
  have vp : 1 ≤ v := by linarith
  have x1 : (1:ℝ) ≤ x := by nlinarith only [lower,one_le_pow₀ q1 (n:=3)]
  have ep : 1 ≤ Real.exp v := Real.one_le_exp (by linarith)
  have ep₂ : 1 ≤ Real.exp (2*v) := Real.one_le_exp (by linarith)
  have Kbound : (K:ℝ)+1 ≤ Real.exp v/48 := by
    have k := Nat.ceil_lt_add_one (sq_nonneg x)
    change (K:ℝ) < x^2+1 at k
    have p := Real.pow_div_factorial_le_exp v (by linarith) 3
    norm_num at p
    have vx : x^2 = 4*q^2*v^2 := by rw [← xv]; ring
    rw [vx] at k
    have full := mul_le_mul_of_nonneg_right big (sq_nonneg v)
    have cube := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000)
      (show 1000 ≤ v by linarith only [big,qsq]) 3
    nlinarith only [k,p,full,cube]
  have eps : ε = 1/q := rfl
  have eg : 0 < ε := by rw [eps]; positivity
  have dg : 0 ≤ δ := by dsimp [δ]; positivity
  have δsmall : δ ≤ ε/2 := div_le_div_of_nonneg_left eg.le (by norm_num) (by linarith)
  have xe : x*ε = 2*v := by dsimp [v]; rw [eps]; field_simp
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have bn : (b:ℝ) ≤ n := by
    have floor := Nat.floor_le (show 0 ≤ Real.sqrt (n:ℝ)/30 by positivity)
    have root := Real.sqrt_le_sqrt (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith)
    rw [Real.sqrt_sq np.le] at root
    change _ ≤ (n:ℝ)
    exact floor.trans (by linarith [Real.sqrt_nonneg (n:ℝ)])
  have small : (b:ℝ)^δ ≤ Real.exp v := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg b) bn dg).trans
    rw [Real.rpow_def_of_pos np]
    apply Real.exp_le_exp.mpr
    change x*δ ≤ v
    nlinarith only [xe,mul_le_mul_of_nonneg_left δsmall (by linarith : 0 ≤ x)]
  have radius : max (Real.exp (h*d)) (⌈(b:ℝ)^δ⌉₊:ℝ) ≤ 2*Real.exp v := by
    apply max_le
    · apply (Real.exp_le_exp.mpr ?_).trans (by linarith : Real.exp v ≤ 2*Real.exp v)
      nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg d),qd,big,q1,sq_nonneg (q-1)]
    · have c := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg b) δ)
      linarith
  have len : (L:ℝ)+1 ≤ 3*Real.exp (2*v) := by
    have p := Real.rpow_le_rpow (Nat.cast_nonneg b) bn eg.le
    rw [Real.rpow_def_of_pos np] at p
    change (b:ℝ)^ε ≤ Real.exp (x*ε) at p
    rw [xe] at p
    have l := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg b) ε)
    change (L:ℝ) < _ at l
    linarith
  apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left radius (by norm_num : (0:ℝ)≤4))
    (by norm_num : (0:ℝ)≤2)) Kbound (by positivity) (by positivity)) len (by positivity) (by positivity)).trans
  rw [Real.rpow_def_of_pos np,show Real.log n*(2*ε)=v+v+2*v by change x*(2*ε)=_; linarith only [xe],
    Real.exp_add,Real.exp_add]
  exact le_of_eq (by ring)

end Capacity.Paper62
