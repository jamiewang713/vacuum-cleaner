import Capacity.BrownianEarlyLastExitScale

/-! The chosen buffer dominates both the initial Brownian error and every
one-step concatenation displacement through floor(r^2/2). -/

noncomputable section
namespace Capacity.Parameters

theorem hundred_dim_cube_le_L {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) : 100 * (d : ℝ) ^ 3 ≤ p.L := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (384000 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hd2 (show 0 ≤ (d : ℝ) ^ 3 by positivity)
  have he := (Real.pow_div_factorial_le_exp ((d : ℝ) / 2) (by positivity) 5).trans
    (p.exp_half_dim_le_L hp)
  norm_num at he
  nlinarith

theorem sqrt_L_le_quarter_buffer {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ))) :
    Real.sqrt p.L ≤ p.a / 4 := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hL := p.hundred_dim_cube_le_L hp hd
  have hL0 : 0 ≤ p.L := by linarith [p.admissible_scale_bounds hp]
  have hpoly : (20 * (d : ℝ)) ^ 2 ≤ p.L := by
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) - 4 by linarith) (sq_nonneg (d : ℝ))]
  have hs := Real.sqrt_le_sqrt hpoly
  rw [Real.sqrt_sq (show 0 ≤ 20 * (d : ℝ) by positivity)] at hs
  have hsq := Real.sq_sqrt hL0
  rw [ha]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  apply (le_div_iff₀ (show 0 < 5 * (d : ℝ) by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg p.L)]

theorem jump_initial_time_log_bounds {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) :
    2 ≤ ⌊p.L ^ (1 / 3 : ℝ)⌋₊ ∧
      Real.log p.L / 6 ≤ Real.log (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L hp)
  have hroot : Real.exp ((d : ℝ) / 6) ≤ p.L ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le (p.exp_half_dim_le_L hp)
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.exp_mul] at h
    have he : (d : ℝ) / 2 * (1 / 3 : ℝ) = (d : ℝ) / 6 := by ring
    simpa only [he] using h
  have h2 : (2 : ℝ) ≤ p.L ^ (1 / 3 : ℝ) := by
    have he := (Real.add_one_le_exp ((d : ℝ) / 6)).trans hroot
    linarith
  have hK : 2 ≤ ⌊p.L ^ (1 / 3 : ℝ)⌋₊ := Nat.le_floor h2
  have hKr : (2 : ℝ) ≤ (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hK
  have hhalf : p.L ^ (1 / 3 : ℝ) / 2 ≤ (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
    have hf := Nat.lt_floor_add_one (p.L ^ (1 / 3 : ℝ))
    linarith
  have hl := Real.log_le_log (show 0 < p.L ^ (1 / 3 : ℝ) / 2 by positivity) hhalf
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hL] at hl
  have hlogL : (d : ℝ) / 2 ≤ Real.log p.L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (p.exp_half_dim_le_L hp)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  exact ⟨hK, by linarith⟩

theorem jump_comparison_scale_bounds {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ))) :
    ⌊p.L ^ (1 / 3 : ℝ)⌋₊ ≤ ⌊p.r ^ 2 / 2⌋₊ ∧
    ⌊p.r ^ 2 / 2⌋₊ ≤ ⌊3 * p.R ^ 2⌋₊ ∧
    (∀ k : ℕ, k ≤ ⌊p.L ^ (1 / 3 : ℝ)⌋₊ →
      ((⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) + k) ^ (1 / 3 + 5 * p.xi) ≤ p.a / 4) ∧
    (∀ n : ℕ, n < ⌊p.r ^ 2 / 2⌋₊ →
      ((n : ℝ) + (n + 1 : ℕ)) ^ (3 * p.xi) ≤ p.a / 2) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hr, hL, _, hR⟩ := p.admissible_scale_bounds hp
  have hL0 : 0 < p.L := by linarith
  have hr0 : 0 < p.r := by linarith
  have hsqrt := p.sqrt_L_le_quarter_buffer hp hd ha
  have hfloor := Nat.floor_le (show 0 ≤ p.L ^ (1 / 3 : ℝ) by positivity)
  have hthird : p.L ^ (1 / 3 : ℝ) ≤ Real.sqrt p.L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hKL : (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ p.L :=
    (hfloor.trans hthird).trans (Real.sqrt_le_self_iff.mpr (Or.inr hL))
  have hLr := p.four_mul_L_le_r hp
  have hKN : ⌊p.L ^ (1 / 3 : ℝ)⌋₊ ≤ ⌊p.r ^ 2 / 2⌋₊ := by
    apply Nat.le_floor
    nlinarith [sq_nonneg (p.r - 1)]
  have hrR : p.r ≤ p.R := hp.2.2.2.1.trans
    (div_le_self (by unfold R; positivity) (by linarith))
  have hN : ⌊p.r ^ 2 / 2⌋₊ ≤ ⌊3 * p.R ^ 2⌋₊ := by
    apply Nat.floor_mono
    nlinarith [pow_le_pow_left₀ hr0.le hrR 2]
  have ha0 : 0 < p.a := by rw [ha]; positivity
  refine ⟨hKN, hN, ?_, ?_⟩
  · intro k hk
    have hK := (p.jump_initial_time_log_bounds hp hd).1
    have hKr : (2 : ℝ) ≤ (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hK
    have hkr : (k : ℝ) ≤ (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hk
    have hbase : (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) + k ≤ p.L := by
      have hs := Real.sq_sqrt hL0.le
      have hs4 : 4 ≤ Real.sqrt p.L := by
        have ht := p.hundred_dim_cube_le_L hp hd
        have h16 : (16 : ℝ) ≤ p.L := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hdR 3]
        have := Real.sqrt_le_sqrt h16
        norm_num at this
        exact this
      nlinarith [hfloor.trans hthird]
    have hξ : 1 / 3 + 5 * p.xi ≤ (1 / 2 : ℝ) := by
      have hi : p.xi ≤ (1 / 100 : ℝ) := by
        unfold xi
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    calc
      _ ≤ ((⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) + k) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) ≤ k by positivity]) hξ
      _ ≤ p.L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = Real.sqrt p.L := (Real.sqrt_eq_rpow p.L).symm
      _ ≤ _ := hsqrt
  · intro n hn
    have hfloorN := Nat.floor_le (show 0 ≤ p.r ^ 2 / 2 by positivity)
    have hnR : ((n + 1 : ℕ) : ℝ) ≤ (⌊p.r ^ 2 / 2⌋₊ : ℝ) := by exact_mod_cast hn
    have hbase : (n : ℝ) + (n + 1 : ℕ) ≤ p.r ^ 2 := by push_cast at hnR ⊢; linarith
    have hexact : (p.r ^ (2 : ℕ)) ^ (3 * p.xi) = p.L ^ (3 / 25 : ℝ) := by
      rw [← Real.rpow_natCast]
      unfold L xi
      rw [← Real.rpow_mul hr0.le, ← Real.rpow_mul hr0.le]
      congr 1
      field_simp
      ring
    calc
      _ ≤ (p.r ^ (2 : ℕ)) ^ (3 * p.xi) :=
        Real.rpow_le_rpow (by positivity) hbase (by unfold xi; positivity)
      _ = p.L ^ (3 / 25 : ℝ) := hexact
      _ ≤ p.L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = Real.sqrt p.L := (Real.sqrt_eq_rpow p.L).symm
      _ ≤ p.a / 2 := by linarith

end Capacity.Parameters
