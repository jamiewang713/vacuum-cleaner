import Paper62.InductionBlockScales

/-! Absolute spatial and probability constants for the dyadic tree in (5.2). -/
noncomputable section
open scoped ENNReal
namespace Capacity.Paper62

theorem induction_block_spatial_budget {d k K h b : ℕ} (hd : 0 < d) (blocks : K*h = b)
    {V y : ℝ} (var : V ≤ 0.16*d*h) (y₁ : 1 ≤ y)
    (levels : (k:ℝ) ≤ 2*y) (leaf : (h:ℝ)^2 ≤ Real.sqrt b) :
    let R := 2*unitVolumeRadius d*(h:ℝ)^2
    let A := Real.exp 1*(2*y*Real.sqrt h*Real.sqrt K)
    let L := 8*Real.sqrt d*(Real.sqrt (K*V)*y+R*y^2)+R
    k*A+L ≤ 100*(d:ℝ)^2*Real.sqrt b*y^3 := by
  intro R A L
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have root := Real.sqrt_nonneg (d:ℝ)
  have unit := normalized_ball_radius_upper hd (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius hd 0)
  have ry := Real.sqrt_nonneg (b:ℝ)
  have y₀ : 0 ≤ y := by linarith
  have prod : (K:ℝ)*h = b := by exact_mod_cast blocks
  have prodRoot : Real.sqrt h*Real.sqrt K = Real.sqrt b := by
    rw [mul_comm,← Real.sqrt_mul (Nat.cast_nonneg K),prod]
  have trunc : R ≤ Real.sqrt d*Real.sqrt b :=
    mul_le_mul (by linarith : 2*unitVolumeRadius d ≤ Real.sqrt d) leaf (sq_nonneg _) root
  have v : V ≤ d*h := var.trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) h)])
  have variance : Real.sqrt (K*V) ≤ Real.sqrt d*Real.sqrt b := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg d),← prod]
    apply Real.sqrt_le_sqrt
    exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg K)).trans_eq (by ring)
  have depth : k*A ≤ 12*Real.sqrt b*y^2 := by
    have a : A ≤ 6*y*Real.sqrt b := by
      dsimp only [A]; rw [mul_assoc (2*y),prodRoot]
      nlinarith only [mul_nonneg (show 0 ≤ 3-Real.exp 1 by linarith [Real.exp_one_lt_d9])
        (mul_nonneg y₀ ry)]
    exact (mul_le_mul levels a (by dsimp [A]; positivity) (by positivity)).trans_eq (by ring)
  have ysq : y ≤ y^2 := by nlinarith only [mul_nonneg y₀ (sub_nonneg.mpr y₁)]
  have ycube : y^2 ≤ y^3 := by nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr y₁)]
  have dpow : (d:ℝ) ≤ (d:ℝ)^2 := by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sub_nonneg.mpr dp)]
  have σ := mul_nonneg root ry
  have leaves : L ≤ 17*d*Real.sqrt b*y^2 := by
    have vterm := mul_le_mul variance ysq y₀ σ
    have rterm := mul_le_mul_of_nonneg_right trunc (sq_nonneg y)
    have add := mul_le_mul_of_nonneg_left (add_le_add vterm rterm) (show 0 ≤ 8*Real.sqrt d by positivity)
    have rsmall : R ≤ d*Real.sqrt b*y^2 := by
      apply trunc.trans
      calc
        _ ≤ (d:ℝ)*Real.sqrt b := mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr dp)) ry
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (y₁.trans ysq)
    dsimp only [L]
    nlinarith only [add,rsmall,congrArg (fun t : ℝ => t*Real.sqrt b*y^2) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d))]
  have one := mul_le_mul_of_nonneg_right dp (mul_nonneg ry (sq_nonneg y))
  have scale := mul_le_mul dpow ycube (sq_nonneg y) (sq_nonneg (d:ℝ))
  nlinarith only [depth,leaves,one,mul_le_mul_of_nonneg_left scale ry,
    mul_nonneg (sq_nonneg (d:ℝ)) (mul_nonneg ry (pow_nonneg y₀ 3))]

theorem induction_block_failure_budget {d n k K h b : ℕ}
    (bn : b ≤ n) (kn : k ≤ n) (Kn : K ≤ n) (dn : d ≤ n) (np : 0 < n)
    (large : 10^12 ≤ Real.log n) (leaf : 4*(Real.log n)^2 ≤ h) :
    let x := Real.log n
    let z := Real.log (2*(n:ℝ))
    let η := ENNReal.ofReal (9*Real.exp (-x^2/8000))
    (b+1:ℕ)*(k*((K:ℝ≥0∞)*η+ENNReal.ofReal (Real.exp (-z^2)))) +
      ENNReal.ofReal (K*Real.exp (-((1-Real.log 2)*h))+2*d*(K+1:ℕ)*Real.exp (-z^2)) ≤
        ENNReal.ofReal (100*Real.exp (-x^2/16000)) := by
  intro x z η
  let E := Real.exp (-x^2/8000)
  have ep : 0 ≤ E := (Real.exp_pos _).le
  have xlo : 10^12 ≤ x := large
  have pos : 0 ≤ x := by linarith
  have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have zl : x ≤ z := by
    dsimp only [z,x]; rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr np.ne')]
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have ez : Real.exp (-z^2) ≤ E := by
    apply Real.exp_le_exp.mpr
    nlinarith only [pow_le_pow_left₀ pos zl 2,sq_nonneg x]
  have eh : Real.exp (-((1-Real.log 2)*h)) ≤ E := by
    change 4*x^2 ≤ h at leaf
    apply Real.exp_le_exp.mpr
    nlinarith only [leaf,sq_nonneg x,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) h)]
  have B : (b:ℝ)+1 ≤ 2*n := by have h' : (b:ℝ) ≤ n := Nat.cast_le.mpr bn; linarith
  have C : (K:ℝ)+1 ≤ 2*n := by have h' : (K:ℝ) ≤ n := Nat.cast_le.mpr Kn; linarith
  have J : (K:ℝ)*(9*E)+Real.exp (-z^2) ≤ 10*n*E := by
    nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Kn : (K:ℝ) ≤ n) ep,ez,
      mul_nonneg (sub_nonneg.mpr n₁) ep]
  have one := mul_le_mul B (mul_le_mul (Nat.cast_le.mpr kn) J (by positivity) (Nat.cast_nonneg (α:=ℝ) n)) (by positivity) (by positivity)
  have two := mul_le_mul (Nat.cast_le.mpr Kn) eh (Real.exp_pos _).le (Nat.cast_nonneg (α:=ℝ) n)
  have three := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr dn) (by norm_num : (0:ℝ) ≤ 2)) C
    (by positivity) (by positivity)) ez (Real.exp_pos _).le (by positivity)
  have absorb : (n:ℝ)^3*E ≤ Real.exp (-x^2/16000) := by
    dsimp only [E]
    rw [← Real.exp_log (Nat.cast_pos.mpr np),← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change 3*x + -x^2/8000 ≤ -x^2/16000
    nlinarith only [mul_nonneg (show 0 ≤ x-48000 by linarith) pos]
  apply (ENNReal.toReal_le_toReal (by dsimp [η]; finiteness) ENNReal.ofReal_ne_top).mp
  simp (disch := first | positivity | finiteness) only [η,ENNReal.toReal_add,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal,ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one]
  change ((b:ℝ)+1)*(k*(K*(9*E)+Real.exp (-z^2)))+
    (K*Real.exp (-((1-Real.log 2)*h))+2*d*((K:ℝ)+1)*Real.exp (-z^2)) ≤ _
  have grow₁ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr n₁)) ep
  have grow₂ := mul_nonneg (mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr n₁)) ep
  nlinarith only [one,two,three,absorb,grow₁,grow₂,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3) ep]

end Capacity.Paper62
