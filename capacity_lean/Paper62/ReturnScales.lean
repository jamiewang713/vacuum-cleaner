import Paper62.BalancedBlocks

/-! Substitution of the return radius into (2.5). -/

noncomputable section
open MeasureTheory

namespace Capacity.Paper62

theorem cutoff_return_scales {d n : ℕ} (hd : 4000000 ≤ d) (hn : d^100 ≤ n) :
    let k := ⌈32768*(d : ℝ)*Real.log (2*n)⌉₊
    2*k ≤ n ∧
    2*((2*(n : ℝ))^(2*d))⁻¹ +
        (96*Real.sqrt k*(2*(n : ℝ)^(1/4 : ℝ)+k^2)/Real.sqrt n)^d ≤
      2*(n : ℝ)^(-(d : ℝ)/5) ∧
    2*(n : ℝ)^(-(d : ℝ)/5) ≤ ((n : ℝ)^10)⁻¹ := by
  intro k
  have hd₁ : 1 ≤ d := by omega
  have hn₁ : 1 ≤ n := (one_le_pow₀ hd₁).trans hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn₁
  let M := (n : ℝ)^(1/100 : ℝ)
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hn₀ _
  have hp (j : ℕ) : M^j = (n : ℝ)^((j : ℝ)/100) := by
    rw [← Real.rpow_natCast M j, ← Real.rpow_mul hn₀.le]
    congr 1; ring
  have h100 : M^100 = n := by simpa using hp 100
  have hdM : (d : ℝ) ≤ M := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg d) hM₀.le (by decide : 100 ≠ 0)).mp
    rw [h100]
    exact_mod_cast hn
  have hM : (4000000 : ℝ) ≤ M := (by exact_mod_cast hd : (4000000 : ℝ) ≤ d).trans hdM
  have hM₁ : 1 ≤ M := by linarith
  have hlog : Real.log (2*n) ≤ 101*M := by
    rw [Real.log_mul (by norm_num) hn₀.ne', ← h100, Real.log_pow]
    have hlogM := Real.log_le_sub_one_of_pos hM₀
    have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num only [Nat.cast_ofNat]
    linarith
  have hlog₀ : 0 ≤ Real.log (2*n) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
    linarith)
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 32768*(d : ℝ)*Real.log (2*n))
  have hk : (k : ℝ) ≤ M^4 := by
    change (k : ℝ) < _ at hceil
    have hprod := mul_le_mul hdM hlog hlog₀ hM₀.le
    have hh := mul_le_mul_of_nonneg_right hM (sq_nonneg M)
    have h34 := pow_le_pow_right₀ hM₁ (by decide : 3 ≤ 4)
    have h₁ : 1 ≤ M^2 := one_le_pow₀ hM₁
    nlinarith only [hceil,hprod,hh,h34,h₁]
  have hkn : 2*k ≤ n := by
    exact_mod_cast (show 2*(k : ℝ) ≤ n by
      rw [← h100]
      calc
        _ ≤ M*M^4 := mul_le_mul (by linarith) hk (Nat.cast_nonneg _) hM₀.le
        _ = M^5 := by ring
        _ ≤ _ := pow_le_pow_right₀ hM₁ (by decide))
  have h25 : (n : ℝ)^(1/4 : ℝ) = M^25 := by rw [hp]; norm_num
  have h50 : Real.sqrt n = M^50 := by rw [Real.sqrt_eq_rpow, hp]; norm_num
  have hsqrt : Real.sqrt k ≤ M^2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨sq_nonneg _, by rwa [← pow_mul]⟩
  have hk₂ : (k : ℝ)^2 ≤ M^25 := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ hM₁ (by decide)
  have hrad : 96*Real.sqrt k*(2*(n : ℝ)^(1/4 : ℝ)+k^2)/Real.sqrt n ≤ (M^20)⁻¹ := by
    rw [h25, h50, div_le_iff₀ (by positivity)]
    calc
      _ ≤ 96*M^2*(2*M^25+M^25) := by gcongr
      _ = 288*M^27 := by ring
      _ ≤ M^3*M^27 := by
        gcongr
        have hh := pow_le_pow_right₀ hM₁ (by decide : 1 ≤ 3)
        rw [pow_one] at hh
        linarith
      _ = (M^20)⁻¹*M^50 := by field_simp
  have htarget : (n : ℝ)^(-(d : ℝ)/5) = ((M^20)^d)⁻¹ := by
    rw [neg_div, Real.rpow_neg hn₀.le, ← pow_mul, hp]
    push_cast; ring_nf
  have hmain : 2*((2*(n : ℝ))^(2*d))⁻¹ ≤ ((M^20)^d)⁻¹ := by
    rw [← div_eq_mul_inv, le_inv_comm₀ (by positivity) (by positivity), inv_div]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), pow_mul]
    calc
      _ ≤ (M^20)^d * (2 : ℝ)^d := by
        gcongr
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd₁)
      _ = (M^20*2)^d := (mul_pow ..).symm
      _ ≤ _ := by
        gcongr
        have hh := pow_le_pow_right₀ hM₁ (by decide : 20 ≤ 100)
        rw [h100] at hh
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
        nlinarith [mul_nonneg (sub_nonneg.mpr hn') hn₀.le]
  rw [htarget]
  refine ⟨hkn, ?_, ?_⟩
  · have hh := pow_le_pow_left₀ (by positivity) hrad d
    rw [inv_pow] at hh
    linarith
  · rw [← div_eq_mul_inv, le_inv_comm₀ (by positivity) (by positivity), inv_div,
      le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← h100, ← pow_mul, ← pow_mul]
    calc
      _ ≤ M^1000*M := by gcongr; linarith
      _ = M^1001 := by ring
      _ ≤ _ := pow_le_pow_right₀ hM₁ (by omega)

end Capacity.Paper62
