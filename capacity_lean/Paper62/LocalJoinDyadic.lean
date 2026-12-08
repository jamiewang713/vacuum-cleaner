import Paper62.BaseMaximalJoin

/-! Summing the deterministic-cut estimates over doubling horizons on one common stream. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace Capacity.Paper62

private theorem doubling_log_cost {u : ℕ} (hu : 2 ≤ u) (k : ℕ) :
    Real.exp (-(Real.log ((2^k*u:ℕ):ℝ))^2/20) ≤
      Real.exp (-(Real.log u)^2/20)*(0.99:ℝ)^k := by
  have up : 0 < (u:ℝ) := by exact_mod_cast (by omega : 0 < u)
  have ul : 1/2 ≤ Real.log u := (by linarith [Real.log_two_gt_d9] : 1/2 ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hu))
  have l2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have product := mul_le_mul ul l2 (by norm_num : (0:ℝ)≤1/2) (by linarith : 0 ≤ Real.log u)
  have ratio : Real.exp (-1/40) ≤ (0.99:ℝ) := by
    rw [show (-1/40:ℝ)=-(1/40) by ring,Real.exp_neg,inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.add_one_le_exp (1/40:ℝ)]
  calc
    _ ≤ Real.exp (-(Real.log u)^2/20+(k:ℝ)*(-1/40)) := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) up.ne',Real.log_pow]
      nlinarith only [mul_le_mul_of_nonneg_left product (Nat.cast_nonneg (α:=ℝ) k),
        sq_nonneg ((k:ℝ)*Real.log 2)]
    _ ≤ _ := by
      rw [Real.exp_add,Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ratio k) (Real.exp_pos _).le

theorem local_join_from_doubling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (err : ℕ → Ω → ℝ)
    {u T : ℕ} (hu : 2 ≤ u) (hT : u ≤ T) {a ξ : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (haξ : a ≤ ξ)
    (tail : ∀ m, u ≤ m → m ≤ T → P {ω | ∃ j ≤ m-u, (m:ℝ)^a < err j ω} ≤
      9*ENNReal.ofReal (Real.exp (-(Real.log m)^2/20))) :
    P {ω | ∃ j ≤ T-u, 2*((u+j:ℕ):ℝ)^ξ < err j ω} ≤ 1000*ENNReal.ofReal (Real.exp (-(Real.log u)^2/20)) := by
  let E (m : ℕ) := {ω | ∃ j ≤ m-u, (m:ℝ)^a < err j ω}
  let F (k : ℕ) := if 2^k*u ≤ T then E (2^k*u) else ∅
  let e := Real.exp (-(Real.log u)^2/20)
  have expPos : 0 ≤ e := (Real.exp_pos _).le
  have sub : {ω | ∃ j ≤ T-u, 2*((u+j:ℕ):ℝ)^ξ < err j ω} ⊆
      E T ∪ ⋃ k ∈ Finset.range (T+1), F k := by
    rintro ω ⟨j,limit,bad⟩
    have cover : u+j ≤ 2^T*u := by
      have fast := Nat.lt_two_pow_self (n:=T)
      exact (show u+j ≤ T by omega).trans (fast.le.trans (Nat.le_mul_of_pos_right _ (by omega)))
    have find : ∃ k : ℕ, u+j ≤ 2^k*u := ⟨T,cover⟩
    let k := Nat.find find
    have right : u+j ≤ 2^k*u := Nat.find_spec find
    have kT : k ≤ T := Nat.find_min' find cover
    have left : 2^k*u ≤ 2*(u+j) := by
      cases z : k with
      | zero => simp; omega
      | succ l =>
        have less := Nat.find_min find (show l < k by omega)
        rw [pow_succ]
        change ¬u+j ≤ 2^l*u at less
        calc
          _ = 2*(2^l*u) := by ring
          _ ≤ _ := Nat.mul_le_mul_left 2 (by omega)
    have enter (m : ℕ) (lo : u+j ≤ m) (hi : m ≤ 2*(u+j)) : ω ∈ E m := by
      refine ⟨j,by omega,lt_of_le_of_lt ?_ bad⟩
      have realhi : (m:ℝ) ≤ 2*((u+j:ℕ):ℝ) := by exact_mod_cast hi
      have base : (1:ℝ) ≤ (u+j:ℕ) := by exact_mod_cast (by omega : 1 ≤ u+j)
      apply (Real.rpow_le_rpow (Nat.cast_nonneg m) realhi ha).trans
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg _)]
      exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ha₁).trans_eq (Real.rpow_one _))
        (Real.rpow_le_rpow_of_exponent_le base haξ) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
    by_cases small : 2^k*u ≤ T
    · right; apply mem_iUnion₂.mpr
      exact ⟨k,Finset.mem_range.mpr (by omega),by simpa only [F,if_pos small] using enter (2^k*u) right left⟩
    · exact Or.inl (enter T (by omega) ((le_of_not_ge small).trans left))
  have terminal : P (E T) ≤ 9*ENNReal.ofReal e := by
    apply (tail T hT le_rfl).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) 9)
    have lu := Real.log_nonneg (show (1:ℝ)≤u by exact_mod_cast (by omega : 1 ≤ u))
    have mono := Real.log_le_log (show 0 < (u:ℝ) by exact_mod_cast (by omega : 0 < u)) (Nat.cast_le.mpr hT)
    linarith only [pow_le_pow_left₀ lu mono 2]
  have each (k : ℕ) (_ : k ∈ Finset.range (T+1)) : P (F k) ≤ ENNReal.ofReal (9*e*(0.99:ℝ)^k) := by
    by_cases small : 2^k*u ≤ T
    · simp only [F,if_pos small]
      have lo : u ≤ 2^k*u := Nat.le_mul_of_pos_left _ (by positivity)
      apply (tail _ lo small).trans
      rw [← ENNReal.ofReal_ofNat (n:=9),← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (doubling_log_cost hu k) (by norm_num : (0:ℝ)≤9)
    · simp only [F,if_neg small,measure_empty,zero_le]
  have geom (M : ℕ) : ∑ k ∈ Finset.range M, (0.99:ℝ)^k = 100*(1-0.99^M) := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  apply (measure_mono sub).trans ((measure_union_le ..).trans ((add_le_add terminal
    ((measure_biUnion_finset_le (μ:=P) _ _).trans (Finset.sum_le_sum each))).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.mul_sum,geom,
    ← ENNReal.ofReal_ofNat (n:=9),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by
      have upper : (0.99:ℝ)^(T+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr upper))),
    ← ENNReal.ofReal_ofNat (n:=1000),← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [mul_nonneg expPos (pow_nonneg (by norm_num : (0:ℝ)≤0.99) (T+1)),expPos]

end Capacity.Paper62
