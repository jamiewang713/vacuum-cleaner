import Capacity.MeshScales
import Capacity.GoodCellLocalExclusion

/-! The inward Brownian boundary layer has width L/d and time (L/d)^2
when the covariance per coordinate is bounded above and below by constants.
These deterministic scale estimates do not assert the entrance probability. -/

noncomputable section

namespace Capacity

def annularEntranceTime (d : ℕ) (L : ℝ) : ℕ := ⌈(L / (d : ℝ)) ^ 2⌉₊

theorem log_dim_le_three_eighths {d : ℕ} (hd : 4 ≤ d) :
    Real.log (d : ℝ) ≤ 3 * (d : ℝ) / 8 := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hlog4 : Real.log (4 : ℝ) ≤ 3 / 2 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hdpos (by norm_num : (0 : ℝ) < 4))
  rw [Real.log_div hdpos.ne' (by norm_num)] at hlog
  linarith

theorem annularEntranceTime_bounds {d : ℕ} {L : ℝ}
    (hd : 4 ≤ d) (hL : Real.exp ((d : ℝ) / 2) ≤ L) :
    1 ≤ annularEntranceTime d L ∧
      (L / (d : ℝ)) ^ 2 ≤ (annularEntranceTime d L : ℝ) ∧
      (annularEntranceTime d L : ℝ) ≤ L ^ 2 := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hLpos : 0 < L := (Real.exp_pos _).trans_le hL
  have hL3 : 3 ≤ L := by
    have he := Real.add_one_le_exp ((d : ℝ) / 2)
    linarith
  have hdiv : 0 < L / (d : ℝ) := div_pos hLpos hdpos
  refine ⟨Nat.one_le_ceil_iff.mpr (sq_pos_of_pos hdiv), Nat.le_ceil _, ?_⟩
  have hceil := Nat.ceil_lt_add_one (sq_nonneg (L / (d : ℝ)))
  have hhalf : L / (d : ℝ) ≤ L / 2 := by
    exact div_le_div_of_nonneg_left hLpos.le (by norm_num) (by linarith)
  have hsq : (L / (d : ℝ)) ^ 2 ≤ (L / 2) ^ 2 :=
    pow_le_pow_left₀ hdiv.le hhalf 2
  change (⌈(L / (d : ℝ)) ^ 2⌉₊ : ℝ) ≤ L ^ 2
  nlinarith [sq_nonneg (L - 3)]

theorem annularEntranceTime_log_bounds {d : ℕ} {L : ℝ}
    (hd : 4 ≤ d) (hL : Real.exp ((d : ℝ) / 2) ≤ L) :
    Real.log L / 2 ≤ Real.log (annularEntranceTime d L : ℝ) ∧
      Real.log (annularEntranceTime d L : ℝ) ≤ 2 * Real.log L := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hLpos : 0 < L := (Real.exp_pos _).trans_le hL
  have hlogL : (d : ℝ) / 2 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have hlogd := log_dim_le_three_eighths hd
  have hb := annularEntranceTime_bounds hd hL
  have hnpos : (0 : ℝ) < annularEntranceTime d L := by exact_mod_cast hb.1
  constructor
  · have hlower := Real.log_le_log (sq_pos_of_pos (div_pos hLpos hdpos)) hb.2.1
    rw [Real.log_pow, Real.log_div hLpos.ne' hdpos.ne'] at hlower
    norm_num at hlower
    linarith
  · have hupper := Real.log_le_log hnpos hb.2.2
    simpa only [Real.log_pow, Nat.cast_ofNat] using hupper

/-- The corrected time keeps a stretched-log error uniform in dimension.
The coefficient c/4 is explicit; no probability or coupling is assumed. -/
theorem annularEntranceTime_error_le {d : ℕ} {L C c : ℝ}
    (hd : 4 ≤ d) (hL : Real.exp ((d : ℝ) / 2) ≤ L)
    (hC : 0 ≤ C) (hc : 0 ≤ c) :
    C * Real.exp (-c * (Real.log (annularEntranceTime d L : ℝ)) ^ 2) ≤
      C * Real.exp (-(c / 4) * (Real.log L) ^ 2) := by
  have hb := (annularEntranceTime_log_bounds hd hL).1
  have hlogL : 0 ≤ Real.log L := by
    apply Real.log_nonneg
    exact (Real.one_le_exp (by positivity)).trans hL
  have hs : (Real.log L / 2) ^ 2 ≤ (Real.log (annularEntranceTime d L : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb 2
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hs hc]

namespace Parameters

theorem entranceTime_le_local_time {d : ℕ} (p : Parameters d) (h : p.AdmissibleScales) :
    (annularEntranceTime d p.L : ℝ) ≤ p.r ^ 2 / 16 := by
  have ht := (annularEntranceTime_bounds (by have := h.1; omega)
    (p.exp_half_dim_le_L h)).2.2
  have hLpos : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L h)
  have hscale := p.four_mul_L_le_r h
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * p.L) hscale 2
  nlinarith

theorem entranceTime_log_bounds {d : ℕ} (p : Parameters d) (h : p.AdmissibleScales) :
    Real.log p.L / 2 ≤ Real.log (annularEntranceTime d p.L : ℝ) ∧
      Real.log (annularEntranceTime d p.L : ℝ) ≤ 2 * Real.log p.L :=
  annularEntranceTime_log_bounds (by have := h.1; omega) (p.exp_half_dim_le_L h)

end Parameters
end Capacity
