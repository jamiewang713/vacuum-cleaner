import Paper62.LocalizedReturn

/-! The summation of the late-hit error on page 14. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical
namespace Capacity.Paper62

private theorem late_cover_log_cost {h : ℝ} (hh : 0 < h) (A : ℝ) : ∀ᶠ d : ℕ in atTop,
    8*Real.log (5000000*Real.sqrt d)+6*Real.log 4+6*A+Real.log 2 ≤ h*d/16 := by
  let C := 8*Real.log 5000000+6*Real.log 4+6*A+Real.log 2
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (32*C/h)
  have logs := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound
    (by linarith : 0 < h/128)
  filter_upwards [grow,logs,eventually_ge_atTop 1] with d big logsmall hd
  have pos : (0:ℝ) < d := by exact_mod_cast hd
  have lc : Real.log (d:ℝ) ≤ h/128*d := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg d),
      abs_of_nonneg pos.le] using logsmall
  have hc := (div_le_iff₀ hh).mp big
  dsimp [C] at hc
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt pos.le]
  linarith

private theorem late_cover_term (d : ℕ) (hd : 192 ≤ d) {x h A m : ℝ}
    (hx : 1 ≤ x) (hh : 0 < h) (hm : 1 ≤ m)
    (large : h*d ≤ Real.log x) (scale : Real.log m ≤ A*d+Real.log x)
    (cost : 8*Real.log (5000000*Real.sqrt d)+6*Real.log 4+6*A+Real.log 2 ≤ h*d/16) :
    x^(-(d:ℝ)/8)+(5000000*Real.sqrt d)^(8*d)*(4*m)^6*2^(d-1)/(x^(1/4:ℝ))^(d-7) ≤
      2*Real.exp (-(h/32)*(d:ℝ)^2)*(x^2)⁻¹ := by
  have dr : (192:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  have xp : 0 < x := by linarith
  have mp : 0 < m := by linarith
  have lx := Real.log_nonneg hx
  let L := Real.log x
  let B := 5000000*Real.sqrt d
  have bp : 0 < B := by dsimp [B]; positivity
  let target := Real.exp (-(h/32)*(d:ℝ)^2)*(x^2)⁻¹
  have logtarget : Real.log target = -(h/32)*(d:ℝ)^2-2*L := by
    dsimp only [target,L]
    rw [Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero (pow_ne_zero 2 xp.ne')),Real.log_exp,Real.log_inv,Real.log_pow]
    norm_num
    ring
  have positive : 0 < target := by dsimp [target]; positivity
  have time := mul_le_mul_of_nonneg_left large dp.le
  have spare := mul_nonneg (sub_nonneg.mpr dr) lx
  have near : x^(-(d:ℝ)/8) ≤ target := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos xp _) positive).mp
    rw [Real.log_rpow xp,logtarget]
    dsimp [L]
    nlinarith only [time,spare,mul_nonneg hh.le (sq_nonneg (d:ℝ))]
  have sumcost := mul_le_mul_of_nonneg_right cost dp.le
  have log4 := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
  have log2 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  have reserve := le_mul_of_one_le_right log4 (show (1:ℝ) ≤ d by linarith)
  have far : B^(8*d)*(4*m)^6*2^(d-1)/(x^(1/4:ℝ))^(d-7) ≤ target := by
    apply (Real.log_le_log_iff (by positivity) positive).mp
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,
      Real.log_mul (by norm_num) mp.ne',Real.log_rpow xp,logtarget]
    push_cast [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_sub (by omega : 7 ≤ d)]
    dsimp [B,L]
    nlinarith only [time,spare,sumcost,scale,log2,reserve,mul_nonneg hh.le (sq_nonneg (d:ℝ))]
  change _ ≤ 2*Real.exp _*_
  calc
    _ ≤ target+target := add_le_add near far
    _ = _ := by dsimp [target]; ring

/-- Once the test lag is at least exp(h d), absorb the dimensional cover
cost into the radial and angular tails. The bound is uniform over the test's
entire remaining horizon and over its frozen history. -/
theorem late_hit_sum_bound {h : ℝ} (hh : 0 < h) {A : ℝ} (hA : 0 ≤ A) : ∀ᶠ d : ℕ in atTop,
    ∀ (t S : ℕ) {smin s : ℝ}, Real.exp (h*d) ≤ t → smin ≤ Real.exp (A*d) → s ≤ t →
      1 ≤ max smin s →
      (∑ j ∈ Finset.Ioc t S, ((j:ℝ)^(-(d:ℝ)/8) + (5000000*Real.sqrt d)^(8*d)*
        (4*max smin s)^6*2^(d-1)/((j:ℝ)^(1/4:ℝ))^(d-7))) ≤ Real.exp (-(h/64)*(d:ℝ)^2) := by
  let T := ∑' j : ℕ, ((j:ℝ)^2)⁻¹
  let C := max 1 (2*T)
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (64*Real.log C/h)
  filter_upwards [late_cover_log_cost hh A,big,eventually_ge_atTop 192] with d cost big hd
  intro t S smin s ht hmin hs hm
  let J := Finset.Ioc t S
  have Cpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have dr : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have absorb : C ≤ Real.exp (h/64*(d:ℝ)^2) := by
    rw [← Real.log_le_log_iff Cpos (Real.exp_pos _),Real.log_exp]
    have h₁ := (div_le_iff₀ hh).mp big
    have h₂ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg d) dr) hh.le
    nlinarith
  have bnd (j) (hj : j ∈ J) :
      (j:ℝ)^(-(d:ℝ)/8) + (5000000*Real.sqrt d)^(8*d)*(4*max smin s)^6*2^(d-1)/((j:ℝ)^(1/4:ℝ))^(d-7) ≤
        2*Real.exp (-(h/32)*(d:ℝ)^2)*((j:ℝ)^2)⁻¹ := by
    have jt : (t:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ioc.mp hj).1.le
    have jp : (1:ℝ) ≤ j := ((Real.one_le_exp (mul_nonneg hh.le (Nat.cast_nonneg _))).trans ht).trans jt
    have hi : h*d ≤ Real.log j := (Real.le_log_iff_exp_le (by linarith)).mpr (ht.trans jt)
    have hM : max smin s ≤ Real.exp (A*d)*j := max_le
      (hmin.trans (le_mul_of_one_le_right (Real.exp_pos _).le jp))
      ((hs.trans jt).trans (le_mul_of_one_le_left (by linarith) (Real.one_le_exp (mul_nonneg hA (Nat.cast_nonneg _)))))
    have logM := Real.log_le_log (by linarith : 0 < max smin s) hM
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith),Real.log_exp] at logM
    exact late_cover_term d hd jp hh hm hi logM cost
  apply (Finset.sum_le_sum bnd).trans
  rw [← Finset.mul_sum]
  have tsumBound : (∑ j ∈ J, ((j:ℝ)^2)⁻¹) ≤ T :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).sum_le_tsum J (fun _ _ => by positivity)
  calc
    _ ≤ 2*Real.exp (-(h/32)*(d:ℝ)^2)*T := mul_le_mul_of_nonneg_left tsumBound (by positivity)
    _ ≤ Real.exp (-(h/32)*(d:ℝ)^2)*C := by
      rw [mul_comm 2,mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left absorb (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The late-hit estimate of §4.3 for the fresh test walk started at v.
Here F is the frozen portion of the history in the collar, with its (4.4)
cover. The cutoff is the manuscript's integer part, and the upper endpoint
may be any test horizon through the finite base horizon. -/
theorem late_localized_hit_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ (h A c : ℝ), 0 < h → 0 ≤ A → 0 < c →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (v : Space d) (F : Set (Space d)), MeasurableSet F →
      ∀ (smin s : ℝ) (S : ℕ), smin ≤ Real.exp (A*d) → Real.exp (h*d) ≤ s → S ≤ baseHorizon α d →
      (∀ u : ℝ, 1 ≤ u → ∃ J : Finset (Space d), F ∩ ball v u ⊆ ⋃ z ∈ J, ball z 1 ∧
        (J.card:ℝ) ≤ (5000000*Real.sqrt d)^(8*d)*(max smin (max s (u+2)))^6) →
      μ {ω | ∃ j ∈ Finset.Ioc ⌊c*s^2/d⌋₊ S, greedyPath (cfg ω).1 v j ∈ F} ≤
        ENNReal.ofReal (Real.exp (-(h/64)*(d:ℝ)^2)) := by
  obtain ⟨h₀,h₀pos,radial⟩ := localized_hit_through_base.{u}
  refine ⟨h₀,h₀pos,?_⟩
  intro h₁ h₁pos h₁le α hα hαle h A c hh hA hc
  have he := Real.one_lt_exp_iff.mpr hh
  filter_upwards [radial h₁ h₁pos h₁le α hα hαle,late_hit_sum_bound hh hA,eventually_ge_atTop 1,
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 100 he).bound (by norm_num : (0:ℝ)<1),
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 he).bound (by positivity : 0<c/2)] with d walk tail hd pol lin
  intro Ω _ μ cfg hp v F hF smin s S hsmin hs hS cover
  have expid : Real.exp (h*d) = (Real.exp h)^d := by rw [mul_comm,Real.exp_nat_mul]
  have power : (d:ℝ)^100 ≤ Real.exp (h*d) := by
    rw [expid]
    simpa only [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg d) _),
      Real.norm_of_nonneg (pow_nonneg (Real.exp_pos h).le _),one_mul] using pol
  have linear : (d:ℝ) ≤ c/2*Real.exp (h*d) := by
    rw [expid]
    simpa only [pow_one,Real.norm_of_nonneg (Nat.cast_nonneg d),
      Real.norm_of_nonneg (pow_nonneg (Real.exp_pos h).le _)] using lin
  have s₁ : 1 ≤ s := (Real.one_le_exp (mul_nonneg hh.le (Nat.cast_nonneg _))).trans hs
  let t := ⌊c*s^2/d⌋₊
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have st : s ≤ t := by
    have big : (d:ℝ) ≤ c/2*s := linear.trans (mul_le_mul_of_nonneg_left hs (by linarith))
    have scale : 2*s ≤ c*s^2/d := (le_div_iff₀ dp).mpr (by nlinarith [mul_le_mul_of_nonneg_right big (by linarith : 0 ≤ s)])
    have floor := Nat.lt_floor_add_one (c*s^2/d)
    dsimp [t]; linarith
  have low : d^100 ≤ t := by exact_mod_cast (power.trans (hs.trans st))
  have bound := walk hp v F hF t S low hS ((5000000*Real.sqrt d)^(8*d)) (max smin s) (by positivity)
    (s₁.trans (le_max_right ..)) (by simpa only [max_assoc] using cover)
  exact bound.trans (ENNReal.ofReal_le_ofReal (tail t S (hs.trans st) hsmin st (s₁.trans (le_max_right ..))))

end Capacity.Paper62
