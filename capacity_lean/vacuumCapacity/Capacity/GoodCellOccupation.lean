import Capacity.AnnularEntranceTime
import Capacity.EscapeOpportunity

/-! The occupation part of Lemma 6 transfers on the stated coupling event,
uniformly over the original scales and with the corrected entrance duration. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity

theorem delayed_late_window_card_ge_half {q : ℝ} (hq : 4 ≤ q) {σ : ℕ}
    (hσ : (σ : ℝ) ≤ q / 4) :
    ⌈q / 2⌉₊ ≤ (Finset.Icc (σ + ⌈q⌉₊) ⌊2 * q⌋₊).card := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ q by linarith)
  have hf := Nat.lt_floor_add_one (2 * q)
  have hle : σ + ⌈q⌉₊ ≤ ⌊2 * q⌋₊ + 1 := by
    exact_mod_cast (show (σ : ℝ) + (⌈q⌉₊ : ℝ) ≤ (⌊2 * q⌋₊ : ℝ) + 1 by linarith)
  apply Nat.ceil_le.mpr
  rw [Nat.card_Icc, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, Nat.cast_add]
  linarith

namespace Parameters

theorem sqrt_R_ge_eight_dim {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    8 * (d : ℝ) ≤ Real.sqrt p.R := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hdpos : (0 : ℝ) < d := by linarith
  have he := Real.pow_div_factorial_le_exp ((d : ℝ) ^ 2) (sq_nonneg _) 3
  norm_num at he
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hd4 5
  norm_num at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow hdpos.le
  have hr : 64 * (d : ℝ) ≤ p.r := by nlinarith [hp.2.2.1]
  have hscale := (le_div_iff₀ hdpos).mp hp.2.2.2.1
  have hR0 : 0 ≤ p.R := by unfold R; positivity
  have hR := mul_le_mul_of_nonneg_right hr hdpos.le
  nlinarith [Real.sq_sqrt hR0, Real.sqrt_nonneg p.R]

theorem occupation_displacement_margin {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    {σ s : ℕ} (hσ : (σ : ℝ) ≤ p.r ^ 2 / 16)
    (hsH : ((σ + s : ℕ) : ℝ) ≤ 2 * p.R ^ 2) :
    p.L + (2 * (σ : ℝ) + s) ^ (3 * p.xi) ≤ p.R / d := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hdpos : (0 : ℝ) < d := by linarith
  have hrpos : 0 < p.r := (Real.exp_pos _).trans_le hp.2.2.1
  have hscale := (le_div_iff₀ hdpos).mp hp.2.2.2.1
  have hrR : p.r ≤ p.R := by nlinarith
  have hR1 : 1 ≤ p.R := (p.admissible_scale_bounds hp).1.trans hrR
  have hσR : (σ : ℝ) ≤ p.R ^ 2 := by
    have hsq := pow_le_pow_left₀ hrpos.le hrR 2
    nlinarith [sq_nonneg p.r]
  have hbase : 2 * (σ : ℝ) + s ≤ 3 * p.R ^ 2 := by
    push_cast at hsH
    linarith
  have hξ0 : 0 ≤ 3 * p.xi := by unfold xi; positivity
  have hξ1 : 3 * p.xi ≤ 1 := by
    unfold xi
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 100 * (d : ℝ))).mpr
    linarith
  have hξhalf : 2 * (3 * p.xi) ≤ 1 / 2 := by
    unfold xi
    field_simp
    linarith
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * (σ : ℝ) + s) hbase hξ0
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ p.R)] at hpow
  have hthree : (3 : ℝ) ^ (3 * p.xi) ≤ 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hξ1
  have hroot : p.R ^ (2 * (3 * p.xi)) ≤ Real.sqrt p.R := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hR1 hξhalf
  have herror : (2 * (σ : ℝ) + s) ^ (3 * p.xi) ≤ 3 * Real.sqrt p.R :=
    hpow.trans (mul_le_mul hthree hroot (by positivity) (by norm_num))
  have hsqrt := p.sqrt_R_ge_eight_dim hp
  have hmul := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg p.R)
  have hL := p.four_mul_L_le_r hp
  have hRd : 0 ≤ p.R := by linarith
  rw [Real.mul_self_sqrt hRd] at hmul
  apply (le_div_iff₀ hdpos).mpr
  have hLscale := mul_le_mul_of_nonneg_right hL hdpos.le
  nlinarith

theorem coupled_escape_occupation {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    (U V : Path d) {E : Set (Space d)} (hesc : V ∈ p.escapeEvent E)
    (σ : ℕ) (hσ : (σ : ℝ) ≤ p.r ^ 2 / 16)
    (hclose : ∀ s : ℕ, p.R ^ 2 ≤ (s : ℝ) → ((σ + s : ℕ) : ℝ) ≤ 2 * p.R ^ 2 →
      dist (U (σ + s)) (V s) ≤ p.L + (2 * (σ : ℝ) + s) ^ (3 * p.xi)) :
    ⌈p.R ^ 2 / 2⌉₊ ≤
      (occupationBlock U (ball 0 ((1 - 3 / (d : ℝ)) * p.R)) ⌊2 * p.R ^ 2⌋₊ 0).card := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hdpos : (0 : ℝ) < d := by linarith
  have hrpos : 0 < p.r := (Real.exp_pos _).trans_le hp.2.2.1
  have hscale := (le_div_iff₀ hdpos).mp hp.2.2.2.1
  have hrR : p.r ≤ p.R := by nlinarith
  have hR4 := (p.admissible_scale_bounds hp).2.2.2
  have hq : 4 ≤ p.R ^ 2 := by nlinarith
  have hσq : (σ : ℝ) ≤ p.R ^ 2 / 4 := by
    have hsq := pow_le_pow_left₀ hrpos.le hrR 2
    nlinarith [sq_nonneg p.r]
  let J := Finset.Icc (σ + ⌈p.R ^ 2⌉₊) ⌊2 * p.R ^ 2⌋₊
  have hsub : J ⊆ occupationBlock U (ball 0 ((1 - 3 / (d : ℝ)) * p.R))
      ⌊2 * p.R ^ 2⌋₊ 0 := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hσk : σ ≤ k := by omega
    let s := k - σ
    have heq : σ + s = k := Nat.add_sub_of_le hσk
    have hslo : p.R ^ 2 ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈p.R ^ 2⌉₊ ≤ s by dsimp [s]; omega))
    have hkH : (k : ℝ) ≤ 2 * p.R ^ 2 :=
      (by exact_mod_cast hk'.2 : (k : ℝ) ≤ (⌊2 * p.R ^ 2⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hsH : ((σ + s : ℕ) : ℝ) ≤ 2 * p.R ^ 2 := by rwa [heq]
    have hsupper : (s : ℝ) ≤ 2 * p.R ^ 2 := by
      push_cast at hsH
      linarith [Nat.cast_nonneg (α := ℝ) σ]
    have hv := hesc.2.2.2 s hslo hsupper
    have hdistance := (hclose s hslo hsH).trans (p.occupation_displacement_margin hp hσ hsH)
    rw [heq] at hdistance
    have htri := dist_triangle (U k) (V s) 0
    have hvdist : dist (V s) 0 < (1 - 4 / (d : ℝ)) * p.R := hv
    have hinner : U k ∈ ball 0 ((1 - 3 / (d : ℝ)) * p.R) := by
      change dist (U k) 0 < _
      have he : (1 - 4 / (d : ℝ)) * p.R + p.R / d =
          (1 - 3 / (d : ℝ)) * p.R := by ring
      linarith
    have hkpos : 0 < k := by
      have hn : 0 < ⌈p.R ^ 2⌉₊ := Nat.ceil_pos.mpr (by linarith)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkpos, by simpa using hk'.2⟩, hinner⟩
  exact (delayed_late_window_card_ge_half hq hσq).trans (Finset.card_le_card hsub)

end Parameters
end Capacity
