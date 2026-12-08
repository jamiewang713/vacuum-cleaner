import Paper62.BrownianLateReturn

/-! The dyadic expanding-ball estimate on page 23, after a deterministic cut q. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal
namespace Capacity.Paper62

private theorem late_dyadic_price {d : ℕ} (hd : 52≤d) (k : ℕ) {t C σ : ℝ}
    (tp : 0<t) (cp : 0<C) (diff : 0.1≤σ) :
    let a := t*2^k
    (4*C*a^(0.48:ℝ)/(σ*Real.sqrt a))^(d-2) ≤
      (40*C*t^(-(1/50):ℝ))^(d-2)*(1/2:ℝ)^k := by
  intro a
  have sp : 0<σ := by linarith only [diff]
  have ap : 0<a := mul_pos tp (by positivity)
  have price : 4*C*a^(0.48:ℝ)/(σ*Real.sqrt a) ≤ 40*C*a^(-(1/50):ℝ) := by
    rw [Real.sqrt_eq_rpow,show 4*C*a^(0.48:ℝ)/(σ*a^(1/2:ℝ)) =
      (4/σ)*C*(a^(0.48:ℝ)/a^(1/2:ℝ)) by ring,← Real.rpow_sub ap]
    norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ sp).mpr (by linarith only [diff])) cp.le) (by positivity)
  apply (pow_le_pow_left₀ (by positivity) price (d-2)).trans
  have split : 40*C*a^(-(1/50):ℝ) =
      (40*C*t^(-(1/50):ℝ))*((2:ℝ)^k)^(-(1/50):ℝ) := by
    rw [show a=t*2^k by rfl,Real.mul_rpow tp.le (by positivity)]; ring
  rw [split,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  have n : (50:ℝ) ≤ ((d-2:ℕ):ℝ) := by exact_mod_cast (show 50≤d-2 by omega)
  apply (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    (show -(1/50:ℝ)*((d-2:ℕ):ℝ)≤ -1 by linarith only [n])).trans_eq
  rw [Real.rpow_neg_one,← inv_pow]; norm_num

/-- For any deterministic cut, sum the eventual Brownian hitting bound over all
dyadic intervals whose elapsed time is at least t. The bound includes continuous
times and is uniform over the starting offset. -/
theorem heavy_ball_dyadic_return {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 52≤d) (v x : Space d) {σ C : ℝ} (diff : 0.1≤σ) (cp : 0<C) (q : ℝ≥0)
    {t : ℝ≥0} (tp : 0<t) :
    Q {f | ∃ u : ℝ≥0, t≤u ∧ q≤u ∧ dist (v+σ • f u) x≤C*((q+u:ℝ≥0):ℝ)^(0.48:ℝ)} ≤
      ENNReal.ofReal (2*(40*C*(t:ℝ)^(-(1/50):ℝ))^(d-2)) := by
  let a (k : ℕ) : ℝ≥0 := t*2^k
  let E (k : ℕ) := {f : BrownianTrajectory d | ∃ u : ℝ≥0, a k≤u ∧
    dist (v+σ • f u) x ≤ 4*C*(a k:ℝ)^(0.48:ℝ)}
  let L := (40*C*(t:ℝ)^(-(1/50):ℝ))^(d-2)
  have tr : (0:ℝ)<t := tp
  have sp : 0<σ := by linarith only [diff]
  have ap (k : ℕ) : 0<a k := mul_pos tp (by positivity)
  have cover : {f : BrownianTrajectory d | ∃ u : ℝ≥0, t≤u ∧ q≤u ∧
      dist (v+σ • f u) x≤C*((q+u:ℝ≥0):ℝ)^(0.48:ℝ)} ⊆ ⋃ k, E k := by
    rintro f ⟨u,tu,qu,hit⟩
    obtain ⟨k,lo,hi⟩ := exists_nat_pow_near ((one_le_div tp).mpr tu) (by norm_num : (1:ℝ≥0)<2)
    have low : a k≤u := by simpa [a,mul_comm] using (le_div_iff₀ tp).mp lo
    have upper : u<2*a k := by
      have h := (div_lt_iff₀ tp).mp hi
      simpa only [a,pow_succ,mul_comm,mul_left_comm,mul_assoc] using h
    refine mem_iUnion.mpr ⟨k,u,low,hit.trans ?_⟩
    have major : ((q+u:ℝ≥0):ℝ)≤4*(a k:ℝ) := by
      push_cast
      linarith only [(show (q:ℝ)≤u from qu),(show (u:ℝ)<2*(a k:ℝ) from upper)]
    have p := Real.rpow_le_rpow (NNReal.coe_nonneg _) major (by norm_num : (0:ℝ)≤0.48)
    rw [Real.mul_rpow (by norm_num) (a k).coe_nonneg] at p
    have c4 : (4:ℝ)^(0.48:ℝ)≤4 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ)≤4) (by norm_num : (0.48:ℝ)≤1)
    linarith only [mul_le_mul_of_nonneg_left (p.trans
      (mul_le_mul_of_nonneg_right c4 (Real.rpow_nonneg (a k).coe_nonneg _))) cp.le]
  have each (k : ℕ) : Q (E k) ≤ ENNReal.ofReal L*(ENNReal.ofReal (1/2:ℝ))^k := by
    apply (brownian_late_ball_hit hQ (by omega) v x sp (by positivity) (ap k)).trans
    have price := late_dyadic_price hd k tr cp diff
    change ((4*C*(a k:ℝ)^(0.48:ℝ))/(σ*Real.sqrt (a k)))^(d-2) ≤ L*(1/2:ℝ)^k at price
    rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2),← ENNReal.ofReal_mul (by dsimp [L]; positivity)]
    exact ENNReal.ofReal_le_ofReal price
  apply ((measure_mono cover).trans (measure_iUnion_le E)).trans
  apply (ENNReal.tsum_le_tsum each).trans_eq
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,
    show (1:ℝ≥0∞)-ENNReal.ofReal (1/2:ℝ) = ENNReal.ofReal (1/2:ℝ) by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by norm_num)]; norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<1/2),← ENNReal.ofReal_mul (by dsimp [L]; positivity)]
  dsimp [L]; congr 1; ring

end Capacity.Paper62
