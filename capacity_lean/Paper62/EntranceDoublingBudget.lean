import Paper62.TestEnvelope
import Capacity.AnnularLadder

/-! The unconditional error budget and entrance exponent of the dyadic iteration on page 22. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem entrance_doubling_budget {c C k q : ℝ} (hc : 0 < c) (hC : 0 < C) (hk : 0 < k)
    (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, let a := (d:ℝ)^20
      ∀ i : ℕ, C*Real.exp (-c*(Real.log ((2:ℝ)^i*a))^2) ≤ (k/a^2)*(q/2)^(i+1) := by
  let L := -Real.log (q/2)
  let B := max (2+L+Real.log C-Real.log k) (L/Real.log 2)
  let M := max 1 (max 2 B/c)
  have logs := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M
  filter_upwards [logs,eventually_ge_atTop 1] with d size hd
  intro a i
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have ap : 0 < a := pow_pos dp _
  have qt : 0 < q/2 := by positivity
  have bp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x := Real.log a
  have xl : M ≤ x := by
    change _ ≤ Real.log ((d:ℝ)^20)
    rw [Real.log_pow]; change M ≤ Real.log d at size
    norm_num
    linarith only [size,(le_max_left 1 (max 2 B/c) : 1 ≤ M)]
  have x1 : 1 ≤ x := (le_max_left ..).trans xl
  have cx : max 2 B ≤ c*x := by
    have h := (le_max_right ..).trans xl
    exact (div_le_iff₀ hc).mp h |>.trans_eq (mul_comm x c)
  have base : 2*x+(Real.log C-Real.log k+L) ≤ c*x^2 := by
    have strong : 2+L+Real.log C-Real.log k ≤ c*x := (le_max_left ..).trans ((le_max_right ..).trans cx)
    have weak : 2 ≤ c*x := (le_max_left ..).trans cx
    nlinarith only [mul_nonneg (by linarith only [weak] : 0 ≤ c*x-2) (by linarith : 0 ≤ x-1),strong]
  have growth : L ≤ c*x*Real.log 2 :=
    (div_le_iff₀ bp).mp ((le_max_right ..).trans ((le_max_right ..).trans cx))
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_mul (pow_pos (by norm_num : (0:ℝ)<2) i).ne' ap.ne',
    Real.log_pow (2:ℝ) i,Real.log_mul (div_pos hk (sq_pos_of_pos ap)).ne' (pow_pos qt _).ne',
    Real.log_div hk.ne' (sq_pos_of_pos ap).ne',Real.log_pow a 2,Real.log_pow (q/2) (i+1)]
  push_cast
  change Real.log C + -c*((i:ℝ)*Real.log 2+x)^2 ≤ Real.log k-2*x+((i:ℝ)+1)*Real.log (q/2)
  rw [show Real.log (q/2) = -L by dsimp only [L]; ring]
  have cross := mul_le_mul_of_nonneg_left growth (Nat.cast_nonneg (α:=ℝ) i)
  have xpos : 0 ≤ x := le_trans zero_le_one x1
  nlinarith only [base,cross,mul_nonneg hc.le (sq_nonneg ((i:ℝ)*Real.log 2)),
    mul_nonneg (mul_nonneg hc.le xpos) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) bp.le)]

theorem entrance_doubling_recurrence {q p : ℝ} (hq : 0 ≤ q) (P err : ℕ → ℝ) (N : ℕ)
    (init : p ≤ P 0) (step : ∀ i < N, q*P i-err i ≤ P (i+1))
    (loss : ∀ i < N, err i ≤ p*(q/2)^(i+1)) :
    ∀ i ≤ N, p*(q/2)^i ≤ P i := by
  simpa only [mul_one,div_one] using annular_ladder_lower P (fun _ => 1) err (N:=N) (θ:=q/2) (h:=1)
    (by positivity) (fun _ _ => by norm_num) rfl init
    (fun i hi => by simpa only [mul_one,div_one,show 2*(q/2)=q by ring] using step i hi)
    (fun i hi => by simpa only [mul_one,div_one] using loss i hi)

theorem entrance_doubling_exponent {q : ℝ} (hq : 0 < q) (q₁ : q ≤ 1) {s : ℝ} {i : ℕ}
    (scale : (2:ℝ)^i ≤ s) : s^(-(Real.log (2/q)/Real.log 2)) ≤ (q/2)^i := by
  have two : (0:ℝ)<2 := by norm_num
  have log₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ex : 0 ≤ Real.log (2/q)/Real.log 2 := div_nonneg (Real.log_nonneg ((one_le_div hq).mpr (by linarith))) log₂.le
  apply (Real.rpow_le_rpow_of_nonpos (pow_pos two i) scale (neg_nonpos.mpr ex)).trans_eq
  rw [Real.rpow_def_of_pos (pow_pos two i),Real.log_pow,Real.log_div two.ne' hq.ne']
  rw [show (i:ℝ)*Real.log 2*(-((Real.log 2-Real.log q)/Real.log 2)) = (i:ℝ)*Real.log (q/2) by
    rw [Real.log_div hq.ne' two.ne']; field_simp; ring]
  rw [Real.exp_nat_mul,Real.exp_log (by positivity)]

end Capacity.Paper62
