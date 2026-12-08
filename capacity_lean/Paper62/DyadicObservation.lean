import Paper62.SlabScales
import Mathlib.Data.Nat.Log

/-! Summing dyadic slab errors up to the observation time in Proposition 2.1. -/

noncomputable section
namespace Capacity.Paper62

private theorem cubic_root_step : (9 : ℝ)/8 ≤ (2 : ℝ)^(1/3 : ℝ) := by
  have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (9/8)^3) (by norm_num : ((9 : ℝ)/8)^3 ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 1/3)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 9/8)] at h
  norm_num at h
  exact h

/-- A bound for the maximum through any dyadic observation, given the
increment bound on its first unit interval and all its doubling intervals. -/
theorem accumulate_dyadic_errors {E : Type*} [NormedAddCommGroup E] (X : ℕ → E) (h₀ : X 0 = 0)
    {K : ℝ} (hK : 0 ≤ K) (s : ℕ) (hbase : ∀ j ≤ 1, ‖X j-X 0‖ ≤ K)
    (hslab : ∀ i < s, ∀ r ≤ 2^i, ‖X (2^i+r)-X (2^i)‖ ≤ K*((2^i : ℕ) : ℝ)^(1/3 : ℝ)) :
    ∀ j ≤ 2^s, ‖X j‖ ≤ 8*K*((2^s : ℕ) : ℝ)^(1/3 : ℝ) := by
  induction s with
  | zero =>
    intro j hj
    have h := hbase j (by simpa using hj)
    simp only [h₀,sub_zero] at h
    simp only [pow_zero,Nat.cast_one,Real.one_rpow,mul_one]
    linarith only [h,hK]
  | succ s ih =>
    have hprev := ih (fun i hi => hslab i (Nat.lt_succ_of_lt hi))
    intro j hj
    let D := ((2^s : ℕ) : ℝ)^(1/3 : ℝ)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hnext : ((2^(s+1) : ℕ) : ℝ)^(1/3 : ℝ) = D*(2 : ℝ)^(1/3 : ℝ) := by
      rw [pow_succ,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (by positivity),Nat.cast_ofNat]
    have hsum : ‖X j‖ ≤ 9*K*D := by
      by_cases h : j ≤ 2^s
      · linarith only [show ‖X j‖ ≤ 8*K*D from hprev j h,mul_nonneg hK hD]
      · have he : 2^s+(j-2^s) = j := by omega
        have hr : j-2^s ≤ 2^s := by rw [pow_succ,Nat.mul_two] at hj; omega
        have hs := hslab s (Nat.lt_succ_self _) (j-2^s) hr
        rw [he] at hs
        have ht := norm_add_le (X j-X (2^s)) (X (2^s))
        rw [sub_add_cancel] at ht
        linarith only [ht,show ‖X j-X (2^s)‖ ≤ K*D from hs,show ‖X (2^s)‖ ≤ 8*K*D from hprev _ le_rfl]
    rw [hnext]
    linarith only [hsum,mul_le_mul_of_nonneg_right cubic_root_step (mul_nonneg hK hD)]

/-- Rounding n to the next power of two and choosing the moment from n
gives the paper's sixth logarithmic power and quadratic logarithmic tail. -/
theorem dyadic_observation_parameters {n N L : ℕ} (hn : 2 ≤ n) (hnL : n ≤ 2^L) (hN : 2^L ≤ N) :
    let s := Nat.clog 2 n
    let n' : ℕ := 2^s
    let p := 4*Real.log (2*n)^2
    s ≤ L ∧ n ≤ n' ∧ 2 ≤ p ∧ 2*Real.log (2*n') ≤ p ∧ 2*p ≤ 100*Real.log (4*N)^2 ∧
      8*(2000000000*p^3)*(n' : ℝ)^(1/3 : ℝ) ≤ 3000000000000*(n : ℝ)^(1/3 : ℝ)*Real.log (2*n)^6 ∧
      (s+1 : ℕ)*(6*Real.exp (-p)) ≤ 6*Real.exp (-(Real.log (2*n))^2) := by
  intro s n' p
  have hs : s ≤ L := Nat.clog_le_of_le_pow hnL
  have hlow : n ≤ n' := Nat.le_pow_clog (by decide) _
  have hspos : 0 < s := Nat.clog_pos (by decide) hn
  have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  change 2^(s-1) < n at hpred
  have hhigh : n' ≤ 2*n := by
    have he : n' = 2^(s-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hspos]
    omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  let x := Real.log (2*n)
  have hlog : 1 ≤ x := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [hn',Real.exp_one_lt_three])
  have hX : x ≤ Real.log (4*N) := Real.log_le_log (by positivity) (by
    have hab : (n : ℝ) ≤ N := by exact_mod_cast hnL.trans hN
    linarith only [hab,hn₀])
  have hX₂ : Real.log (2*n') ≤ 2*x := by
    rw [show 2*x = Real.log ((2*(n : ℝ))^2) by rw [Real.log_pow]; rfl]
    have hpos : 0 < (n' : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
    apply Real.log_le_log (by positivity)
    have h' : (n' : ℝ) ≤ 2*n := by exact_mod_cast hhigh
    nlinarith only [h',mul_le_mul_of_nonneg_left hn' hn₀.le]
  have hx : x ≤ x^2 := by nlinarith only [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ x)]
  change _ ∧ _ ∧ 2 ≤ 4*x^2 ∧ _ ≤ 4*x^2 ∧ 2*(4*x^2) ≤ _ ∧ _ ∧ _
  refine ⟨hs,hlow,by linarith only [hlog,hx],by linarith only [hX₂,hx],?_,?_,?_⟩
  · nlinarith only [sq_nonneg x,pow_le_pow_left₀ (by linarith : 0 ≤ x) hX 2]
  · have hr : (n' : ℝ)^(1/3 : ℝ) ≤ 2*(n : ℝ)^(1/3 : ℝ) := by
      have h := Real.rpow_le_rpow (Nat.cast_nonneg n') (by exact_mod_cast hhigh : (n' : ℝ) ≤ 2*n) (by norm_num : (0 : ℝ) ≤ 1/3)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n)] at h
      apply h.trans
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1/3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    change 8*(2000000000*(4*x^2)^3)*(n' : ℝ)^(1/3 : ℝ) ≤ 3000000000000*(n : ℝ)^(1/3 : ℝ)*x^6
    nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ x^6 by positivity),
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1/3)) (show 0 ≤ x^6 by positivity)]
  · have hcard : (s+1 : ℕ) ≤ n' := by
      change s+1 ≤ 2^s
      exact Nat.lt_two_pow_self
    have he : ((s+1 : ℕ) : ℝ) ≤ Real.exp x := by
      rw [Real.exp_log (by positivity : 0 < 2*(n : ℝ))]
      exact_mod_cast hcard.trans hhigh
    change ((s+1 : ℕ) : ℝ)*(6*Real.exp (-(4*x^2))) ≤ 6*Real.exp (-x^2)
    calc
      _ ≤ Real.exp x*(6*Real.exp (-(4*x^2))) := by gcongr
      _ = 6*Real.exp (x-4*x^2) := by rw [sub_eq_add_neg,Real.exp_add]; ring
      _ ≤ _ := by gcongr; linarith only [hx,sq_nonneg x]

end Capacity.Paper62
