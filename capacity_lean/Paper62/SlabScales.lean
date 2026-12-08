import Paper62.FiniteMaximumMoment

/-! The rounded block length and the error scales in equation (2.9). -/

noncomputable section
namespace Capacity.Paper62

theorem dyadic_slab_sizes (h : ℕ) :
    let b : ℕ := 2^(h/3)
    let n : ℕ := 2^(h-h/3)
    let m : ℕ := 2^h
    n*b = m ∧ b^2 ≤ n ∧ n ≤ 4*b^2 ∧ (b : ℝ) ≤ (m : ℝ)^(1/3 : ℝ) := by
  intro b n m
  have he : n*b = m := by
    dsimp only [n,b,m]
    rw [← pow_add,Nat.sub_add_cancel (Nat.div_le_self ..)]
  have hn : n = b^2*2^(h%3) := by
    dsimp only [n,b]
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  have hl : b^2 ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hu : n ≤ 4*b^2 := by
    rw [hn,mul_comm 4]
    exact Nat.mul_le_mul_left _ (show 2^(h%3) ≤ 2^2 from Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨he,hl,hu,?_⟩
  have hc : b^3 ≤ m := by simpa only [← he,pow_succ b 2] using Nat.mul_le_mul_right b hl
  have hr : ((b : ℝ)^3)^(1/3 : ℝ) ≤ (m : ℝ)^(1/3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hc) (by norm_num)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg b)] at hr
  norm_num at hr
  exact hr

/-- A deterministic half width covering the clock error and one full
mean block time, followed by the sum of the four spatial errors. -/
theorem dyadic_slab_error_budget {b n m p : ℝ} (hb : 1 ≤ b) (hn : 0 ≤ n)
    (hnup : n ≤ 4*b^2) (hm : m = n*b) (hp : 2 ≤ p) :
    let H := 10000000000*b^2*p^5
    Real.exp 1*(1061683200*b*Real.sqrt n*p^4*Real.sqrt p) ≤ H ∧ 4*b ≤ H ∧
    Real.exp 1*p*Real.sqrt p*(432*Real.sqrt n+720*Real.sqrt b) +
      1024*Real.exp 1*Real.sqrt (H*p) +
      (288/Real.sqrt b)*(Real.exp 1*(64*Real.sqrt (m*p))) ≤ 1000000000*b*p^3 := by
  intro H
  have hb₀ : 0 < b := by linarith
  have hp₀ : 0 < p := by linarith
  have hrn : Real.sqrt n ≤ 2*b := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hnup])
  have hrb : Real.sqrt b ≤ b := (Real.sqrt_le_left hb₀.le).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hb hb₀.le])
  have hpp : 1 ≤ p := by linarith
  have hrp : Real.sqrt p ≤ p := (Real.sqrt_le_left hp₀.le).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hpp hp₀.le])
  have he := Real.exp_one_lt_three.le
  have hroot : Real.sqrt (H*p) = 100000*b*p^3 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity : 0 < 100000*b*p^3)).mpr
    dsimp only [H]
    ring
  have h5 : 1 ≤ p^5 := one_le_pow₀ hpp
  have h3 : p^2 ≤ p^3 := pow_le_pow_right₀ hpp (by decide)
  have h4 : Real.sqrt p ≤ p^3 := hrp.trans (by simpa using pow_le_pow_right₀ hpp (by decide : 1 ≤ 3))
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 3*(1061683200*b*(2*b)*p^4*p) := by gcongr
      _ ≤ H := by dsimp only [H]; nlinarith only [mul_nonneg (sq_nonneg b) (pow_nonneg hp₀.le 5)]
  · have hbb : b ≤ b^2 := by simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 2)
    have h := le_mul_of_one_le_right (sq_nonneg b) h5
    dsimp only [H]
    nlinarith only [hbb,h,hb₀]
  · have hwalk : Real.exp 1*p*Real.sqrt p*(432*Real.sqrt n+720*Real.sqrt b) ≤ 4752*b*p^3 := by
      calc
        _ ≤ 3*p*p*(432*(2*b)+720*b) := by gcongr
        _ = 4752*b*p^2 := by ring
        _ ≤ _ := by gcongr
    have hgrid : 1024*Real.exp 1*Real.sqrt (H*p) ≤ 307200000*b*p^3 := by
      rw [hroot]
      calc
        _ ≤ 1024*3*(100000*b*p^3) := by gcongr
        _ = _ := by ring
    have hc : (288/Real.sqrt b)*(Real.exp 1*(64*Real.sqrt (m*p))) ≤ 110592*b*p^3 := by
      rw [hm,Real.sqrt_mul (mul_nonneg hn hb₀.le),Real.sqrt_mul hn]
      have hb' : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb₀).ne'
      calc
        _ = 18432*Real.exp 1*Real.sqrt n*Real.sqrt p := by field_simp; ring
        _ ≤ 18432*3*(2*b)*p^3 := by gcongr
        _ = _ := by ring
    nlinarith only [hwalk,hgrid,hc,mul_nonneg hb₀.le (pow_nonneg hp₀.le 3)]

end Capacity.Paper62
