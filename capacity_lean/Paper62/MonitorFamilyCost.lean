import Paper62.SpatialLocalization

/-! Cardinality and simultaneous tail cost for the two deterministic monitor families. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Paper62

theorem monitor_family_card {d : ℕ} {R mesh lo top r : ℝ} (large : 7 ≤ R) (hm : 1 ≤ mesh)
    (hr : 0 ≤ r) (rR : r ≤ 2.7*R) (hl : 1 ≤ lo) (ht : 0 ≤ top) (tR : top ≤ R)
    (G : Finset (Space d)) (S : Finset ℝ) (ng : (G.card:ℝ) ≤ 2*(1+2*r/mesh)^d)
    (ns : (S.card:ℝ) ≤ top/lo+2) :
    ((G ×ˢ S).card:ℝ) ≤ 4*R^(2*d+1) := by
  have rp : 0 < R := by linarith
  have gr : 1+2*r/mesh ≤ R^2 := by
    nlinarith [div_le_self (show 0 ≤ 2*r by positivity) hm,mul_nonneg rp.le (show 0 ≤ R-7 by linarith)]
  have n : (G.card:ℝ) ≤ 2*(R^2)^d := ng.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) gr _) (by norm_num))
  have sn : (S.card:ℝ) ≤ 2*R := by linarith [div_le_self ht hl]
  rw [Finset.card_product,Nat.cast_mul,pow_succ,pow_mul]
  exact (mul_le_mul n sn (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

theorem monitor_family_failure {d : ℕ} {R : ℝ} (rp : 0 < R) (dr : (d:ℝ) ≤ Real.log R)
    (large : 16 ≤ Real.log R) :
    (8*R^(2*d+1))*((30*d*Real.log R+1)*Real.exp (-(Real.log R)^3)) ≤ Real.exp (-2*(Real.log R)^2) := by
  let l := Real.log R
  change (d:ℝ) ≤ l at dr
  change 16 ≤ l at large
  have lp : 0 ≤ l := by linarith
  have net : 8*R^(2*d+1) ≤ Real.exp (4*l^2) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<8),← Real.exp_log rp,← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change Real.log 8+(2*d+1:ℕ)*l ≤ 4*l^2
    push_cast
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),mul_le_mul_of_nonneg_right dr lp,
      mul_nonneg lp (show 0 ≤ l-16 by linarith)]
  have pref : 30*d*l+1 ≤ Real.exp (2*l^2) := by
    have e := Real.add_one_le_exp (l^2)
    have ep := sq_nonneg (Real.exp (l^2))
    have sq := pow_le_pow_left₀ (show 0 ≤ l^2+1 by positivity) e 2
    rw [show 2*l^2=(2:ℕ)*l^2 by norm_num,Real.exp_nat_mul]
    have big : 30 ≤ l^2 := by nlinarith [mul_nonneg lp (by linarith : 0 ≤ l-16)]
    nlinarith only [mul_le_mul_of_nonneg_right big (sq_nonneg l),mul_le_mul_of_nonneg_right dr lp,sq,sq_nonneg l]
  change _*((30*d*l+1)*Real.exp (-(l^3))) ≤ Real.exp (-2*l^2)
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul net pref (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right large (sq_nonneg l),sq_nonneg l]

end Capacity.Paper62
