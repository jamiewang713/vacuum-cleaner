import Paper62.LastExitCapacity

/-! The choice of overlap level following (4.2). Its multiplier is
uniform in dimension and the power of the radius is independent of B. -/
noncomputable section
open Filter
open scoped Topology

namespace Capacity.Paper62

theorem last_exit_base_error {α : ℝ} (hα : 0 < α) (B : ℝ) :
    ∀ᶠ d : ℕ in atTop, Real.exp (-(Real.log (4*baseHorizon α d))^8) ≤ Real.exp (-B*d)/4 := by
  obtain ⟨D,hD⟩ := exists_nat_ge ((B+Real.log 4+1)/α^2)
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 1] with d hd hd₁
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd₁
  let N := baseHorizon α d
  have hn : Real.exp (Real.exp (α*d)) < (N:ℝ) := (baseHorizon_spec α d).1.1.2
  have hlog := Real.log_le_log (Real.exp_pos (Real.exp (α*d))) (show Real.exp (Real.exp (α*d)) ≤ 4*(N:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) N])
  rw [Real.log_exp] at hlog
  have h₁ : 1 ≤ Real.log (4*(N:ℝ)) := (Real.one_le_exp (by positivity : 0 ≤ α*d)).trans hlog
  have hαd := Real.add_one_le_exp (α*d)
  have hpow := pow_le_pow_left₀ (show 0 ≤ α*d by positivity) (show α*d ≤ Real.log (4*(N:ℝ)) by linarith) 2
  have hlarge := (div_le_iff₀ (sq_pos_of_pos hα)).mp (hD.trans (Nat.cast_le.mpr hd))
  have hscale := mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α := ℝ) d)
  have h8 := pow_le_pow_right₀ h₁ (by decide : 2 ≤ 8)
  have he : B*d + Real.log 4 ≤ (Real.log (4*(N:ℝ)))^8 := by
    nlinarith only [hpow,hscale,h8,hd',mul_le_mul_of_nonneg_right hd' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  calc
    _ = Real.exp (-(Real.log (4*(N:ℝ)))^8+Real.log 4) := by rw [Real.exp_add,Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem last_exit_level_choice {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {B : ℝ}, 0 ≤ B → ∀ {α : ℝ}, 0 < α → ∀ᶠ d : ℕ in atTop,
    ∀ {s g : ℝ} {T : ℕ}, 1 ≤ s → (T:ℝ) ≤ s^2 → Real.exp (-B*d) ≤ g →
    let k := ⌈C*(1+B+Real.log (2*s)/d)⌉₊
    1 ≤ (k:ℝ) ∧ Real.exp (-(Real.log (4*baseHorizon α d))^8) + (T+1)*Real.exp (-c*d*k) ≤ g/2 ∧
      Real.exp (2*k) ≤ Real.exp (2+2*C*(1+B)+2*C*Real.log 2)*s^(2*C/(d:ℝ)) := by
  let C := max 1 (4/c)
  have hC : 1 ≤ C := le_max_left .. 
  have hCc : 4 ≤ C*c := (div_le_iff₀ hc).mp (le_max_right ..)
  refine ⟨C,hC,?_⟩
  intro B hB α hα
  filter_upwards [last_exit_base_error hα B,eventually_ge_atTop 1] with d hbase hd
  intro s g T hs hT hg k
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by linarith
  let L := Real.log (2*s)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hq : 1 ≤ 1+B+L/d := by linarith [div_nonneg hL hd₀.le]
  have hk : C*(1+B+L/d) ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < C*(1+B+L/d)+1 := Nat.ceil_lt_add_one (by positivity)
  have one := (one_le_mul_of_one_le_of_one_le hC hq).trans hk
  refine ⟨one,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hk (mul_nonneg hc.le hd₀.le)
    have hh := mul_le_mul_of_nonneg_right hCc (show 0 ≤ (1+B+L/d)*d by positivity)
    have hcancel : L/d*d=L := div_mul_cancel₀ _ hd₀.ne'
    have hcost : B*d+4*L ≤ c*d*k := by
      nlinarith only [h,hh,hcancel,hd₀.le,mul_nonneg hB hd₀.le]
    have hs₁ : 1 ≤ s^2 := one_le_pow₀ hs
    have hsize : 4*((T:ℝ)+1) ≤ (2*s)^4 := by
      nlinarith [one_le_pow₀ hs (n := 4),pow_le_pow_right₀ hs (by decide : 2 ≤ 4)]
    have hlog := Real.log_le_log (by positivity : (0:ℝ)<4*((T:ℝ)+1)) hsize
    rw [Real.log_pow] at hlog
    have he : 4*((T:ℝ)+1)*Real.exp (-c*d*k) ≤ Real.exp (-B*d) := by
      rw [← Real.exp_log (by positivity : (0:ℝ)<4*((T:ℝ)+1)),← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp [L] at hcost; push_cast at hlog; linarith)
    linarith
  · rw [Real.rpow_def_of_pos (by linarith : 0<s),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [L] at hk'
    rw [Real.log_mul (by norm_num) (by linarith : s ≠ 0),add_div] at hk'
    have hlog : Real.log 2 / d ≤ Real.log 2 := div_le_self (Real.log_nonneg (by norm_num)) hd'
    have hprod := mul_le_mul_of_nonneg_left hlog (show 0 ≤ C by linarith)
    simp only [div_eq_mul_inv] at hk' hprod ⊢
    nlinarith only [hk',hprod]

end Capacity.Paper62
