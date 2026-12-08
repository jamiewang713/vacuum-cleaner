import Paper62.BrownianLateReturn
import Mathlib.Order.Filter.AtTopBot.Floor

/-! Return to the starting child on page 25, after the burn-in. The exact
centered heat potential gives the dimension gain uniformly in the initial offset. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal
namespace Capacity.Paper62

private theorem child_gamma_lower : ∀ᶠ d : ℕ in atTop,
    (128:ℝ)^((d:ℝ)/2-1)≤Real.Gamma ((d:ℝ)/2-1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (FloorSemiring.eventually_mul_pow_lt_factorial_sub (1:ℝ) 128 2)
  filter_upwards [eventually_ge_atTop (2*N+10)] with d hd
  let n := d/2
  have nN : N≤n := by dsimp [n]; omega
  have n4 : 4≤n := by dsimp [n]; omega
  have upper : d≤2*n+1 := by dsimp [n]; omega
  have lower : 2*n≤d := by dsimp [n]; omega
  have ur : (d:ℝ)≤2*(n:ℝ)+1 := by exact_mod_cast upper
  have lr : 2*(n:ℝ)≤(d:ℝ) := by exact_mod_cast lower
  have cost := (hN n nN).le
  simp only [one_mul] at cost
  calc
    _ ≤ (128:ℝ)^(n:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ur])
    _ = (128:ℝ)^n := Real.rpow_natCast .. 
    _ ≤ ((n-2).factorial:ℝ) := cost
    _ = Real.Gamma (((n-2:ℕ):ℝ)+1) := (Real.Gamma_nat_eq_factorial _).symm
    _ ≤ _ := by
      apply Real.Gamma_strictMonoOn_Ici.monotoneOn
      · change (2:ℝ)≤((n-2:ℕ):ℝ)+1; exact_mod_cast (show 2≤n-2+1 by omega)
      · change (2:ℝ)≤(d:ℝ)/2-1
        have : (4:ℝ)≤n := by exact_mod_cast n4
        linarith only [lr,this]
      · rw [Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat]
        linarith only [lr]

theorem child_brownian_starting_core : ∀ᶠ d : ℕ in atTop,
    ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
    ∀ (v x : Space d) {r σ : ℝ}, 0<r → 0.1≤σ → ∀ t : ℝ≥0, 36*r^2≤(t:ℝ) →
      Q {f | ∃ u : ℝ≥0, t≤u ∧ dist (v+σ • f u) x≤4*r} ≤ ENNReal.ofReal ((1/2:ℝ)^(d-2)) := by
  filter_upwards [child_gamma_lower,eventually_ge_atTop 6] with d gamma hd
  intro Q hQ v x r σ rp diff t time
  have dr : (6:ℝ)≤d := by exact_mod_cast hd
  have tp : 0<(t:ℝ) := lt_of_lt_of_le (by positivity : 0<36*r^2) time
  have sp : 0<σ := by linarith only [diff]
  let s := 16*Real.sqrt (t:ℝ)
  have sl : 0<s := mul_pos (by norm_num) (Real.sqrt_pos.mpr tp)
  have root : 6*r≤Real.sqrt (t:ℝ) := by nlinarith only [time,Real.sq_sqrt tp.le,Real.sqrt_nonneg (t:ℝ),rp]
  have scale : 8*r≤σ*s := by
    dsimp only [s]
    nlinarith only [mul_le_mul_of_nonneg_right diff (Real.sqrt_nonneg (t:ℝ)),root,rp]
  have cap : 4*r/(σ*s)≤1/2 := (div_le_iff₀ (mul_pos sp sl)).mpr (by linarith only [scale])
  apply (brownian_late_ball_hit_of_open (t:=t) (s:=s) v x sp (mul_pos (by norm_num) rp) ?_).trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) cap (d-2)))
  intro z a pa
  apply brownian_late_open_ball_of_potential hQ hd z pa sl
  apply (brownian_green_shift_le_center hQ z (show 0<t from tp)).trans
  rw [brownian_green_center (by omega) hQ (show 0<t from tp),radialGreen_eq (by omega) sl]
  apply ENNReal.ofReal_le_ofReal
  let e := (d:ℝ)/2-1
  have ep : 1≤e := by dsimp only [e]; linarith only [dr]
  have sq : s^2/2=128*(t:ℝ) := by dsimp only [s]; rw [mul_pow,Real.sq_sqrt tp.le]; ring
  rw [sq,show 1-(d:ℝ)/2= -e by dsimp only [e]; ring,Real.mul_rpow (by norm_num : (0:ℝ)≤128) tp.le,
    Real.rpow_neg (by norm_num : (0:ℝ)≤128)]
  have gain : (128:ℝ)^e * ((128:ℝ)^e)⁻¹=1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne'
  calc
    _ ≤ (t:ℝ)^(-e) := div_le_self (Real.rpow_nonneg tp.le _) ep
    _ = ((128:ℝ)^e)⁻¹*(t:ℝ)^(-e)*(128:ℝ)^e := by linear_combination -(t:ℝ)^(-e)*gain
    _ ≤ _ := mul_le_mul_of_nonneg_left gamma (by positivity)

end Capacity.Paper62

