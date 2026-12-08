import Paper62.HeavyBallCutoffScale
import Paper62.RetainedCubes

/-! The multiplicity of the retained cells and the total two-prefix error on page 23. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Capacity.Paper62

/-- Count the actual retained indices in their coordinate box for arbitrary test center. -/
theorem retained_cube_count {d : ℕ} (hd : 1≤d) (x : Space d) (F : Set (Space d)) {s ℓ : ℝ}
    (s1 : 1≤s) (l1 : 1≤ℓ) : ((retainedCubeIndices x s ℓ F).card:ℝ)≤(400*d*s)^d := by
  classical
  let h := ℓ/(100*Real.sqrt d)
  let lo (i : Fin d) := ⌈(x i-1.7*s)/h⌉
  let hi (i : Fin d) := ⌊(x i+1.7*s)/h⌋
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have d1 : (1:ℝ)≤d := by exact_mod_cast hd
  have sp := zero_lt_one.trans_le s1
  have lp := zero_lt_one.trans_le l1
  have hp : 0<h := by dsimp only [h]; positivity
  have root : Real.sqrt d≤d := Real.sqrt_le_iff.mpr ⟨dp.le,le_self_pow₀ d1 (by decide : 2≠0)⟩
  have ds : 1≤(d:ℝ)*s := one_le_mul_of_one_le_of_one_le d1 s1
  have width : 3.4*s/h≤340*d*s := by
    dsimp only [h]; rw [div_div_eq_mul_div]
    apply (div_le_iff₀ lp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right root sp.le,mul_le_mul_of_nonneg_left l1 (show 0≤340*(d:ℝ)*s by positivity)]
  have entry (i : Fin d) : (((Finset.Icc (lo i) (hi i)).card:ℕ):ℝ)≤400*d*s := by
    rw [Int.card_Icc]
    by_cases hpos : 0≤hi i+1-lo i
    · have eq : (((hi i+1-lo i).toNat:ℕ):ℝ)=(hi i:ℝ)+1-lo i := by exact_mod_cast Int.toNat_of_nonneg hpos
      rw [eq]
      have left := Int.le_ceil ((x i-1.7*s)/h)
      have right := Int.floor_le ((x i+1.7*s)/h)
      change _≤(lo i:ℝ) at left
      change (hi i:ℝ)≤_ at right
      rw [add_div] at right
      rw [sub_div] at left
      have units : 3.4*s/h=2*(1.7*s/h) := by ring
      linarith only [width,units,ds,left,right]
    · rw [Int.toNat_eq_zero.mpr (by omega),Nat.cast_zero]; positivity
  have card : (retainedCubeIndices x s ℓ F).card≤(Finset.Icc lo hi).card := Finset.card_filter_le ..
  calc
    _ ≤ (((Finset.Icc lo hi).card:ℕ):ℝ) := by exact_mod_cast card
    _ = ∏ i, (((Finset.Icc (lo i) (hi i)).card:ℕ):ℝ) := by rw [Pi.card_Icc,Nat.cast_prod]
    _ ≤ ∏ _i : Fin d, (400*(d:ℝ)*s) := Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => entry i)
    _ = _ := by simp

/-- The full sum over tested times and retained cubes fits half the product of
the two proven test masses at the manuscript's radii. -/
theorem heavy_ball_comparison_budget {α B G C a : ℝ} (ap : 0<α) (hB : 0≤B) (Gp : 0≤G) (Cp : 0≤C) (expPos : 0≤a) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d<n →
      let R := ⌊Real.sqrt n/10⌋₊
      let γ := 1/(10*((d:ℝ)+B+1))
      let δ := γ/(100*(10*((d:ℝ)+1)))
      ∀ s : ℝ, (⌈(R:ℝ)^δ⌉₊:ℝ)≤s →
      let ℓ := s^γ
      let T := ⌊(1/4096)*s^2/d⌋₊
      ∀ (x : Space d) (F : Set (Space d)),
      (T:ℝ≥0∞)*(retainedCubeIndices x s ℓ F).card*(2000*ENNReal.ofReal (Real.exp (-(Real.log ℓ)^2/500))) ≤
        ENNReal.ofReal (Real.exp (-G*d))*ENNReal.ofReal (Real.exp (-C*(d:ℝ)^4)*ℓ^(-a))/2 := by
  filter_upwards [heavy_ball_buffer_log_scale ap hB,entrance_log_scale ap 5 8,induction_log_scales ap,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (B+1) (500*(3000+G+C+a))),eventually_ge_atTop 2]
    with d cutoff grow scales huge hd
  intro n beyond R γ δ s band ℓ T x F
  have d1 : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have dp := zero_lt_one.trans_le d1
  have gp : 0<γ := by dsimp only [γ]; positivity
  have r1 : (1:ℝ)≤R := by
    have hR := (scales n beyond).1
    change Real.exp (α*d)/3≤Real.log R at hR
    have rp : 0<R := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,Real.log_zero] at hR; linarith [Real.exp_pos (α*d)]
    exact_mod_cast rp
  have s1 : 1≤s := (Real.one_le_rpow r1 (by dsimp only [δ]; positivity)).trans ((Nat.le_ceil _).trans band)
  have sp := zero_lt_one.trans_le s1
  have l1 : 1≤ℓ := Real.one_le_rpow s1 gp.le
  have lp := zero_lt_one.trans_le l1
  let L := Real.log ℓ
  have scale : (d:ℝ)^8≤L := grow.trans (cutoff n beyond s band)
  have L1 : 1≤L := (one_le_pow₀ d1 (n:=8)).trans scale
  have Lp := zero_lt_one.trans_le L1
  have logid : Real.log s=10*((d:ℝ)+B+1)*L := by
    dsimp only [L,ℓ,γ]; rw [Real.log_rpow sp]; field_simp
  have logs : Real.log s≤20*d*L := by
    rw [logid]
    nlinarith only [mul_le_mul_of_nonneg_right ((le_max_left ..).trans huge) Lp.le]
  have d4 : 1≤(d:ℝ)^4 := one_le_pow₀ d1
  have dd4 : (d:ℝ)≤(d:ℝ)^4 := le_self_pow₀ d1 (by decide : 4≠0)
  have d24 : (d:ℝ)^2≤(d:ℝ)^4 := pow_le_pow_right₀ d1 (by decide : 2≤4)
  have charge : 500*(3000+G+C+a)*(d:ℝ)^4≤L := by
    apply le_trans _ ((pow_le_pow_right₀ d1 (by decide : 5≤8)).trans scale)
    nlinarith only [mul_le_mul_of_nonneg_right ((le_max_right ..).trans huge) (pow_nonneg dp.le 4)]
  have price : s^2*(400*(d:ℝ)*s)^d*(2000*Real.exp (-L^2/500)) ≤ Real.exp (-G*d)*(Real.exp (-C*(d:ℝ)^4)*ℓ^(-a))/2 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.log_div,Real.log_mul,Real.log_pow,Real.log_exp,Real.log_rpow]
    change 2*Real.log s+d*(Real.log 400+Real.log d+Real.log s)+(Real.log 2000+-L^2/500) ≤
      -G*d+(-C*(d:ℝ)^4+-a*L)-Real.log 2
    have lhs : (2+(d:ℝ))*Real.log s ≤ 60*(d:ℝ)^4*L := by
      nlinarith only [mul_le_mul_of_nonneg_left logs (show 0≤2+(d:ℝ) by positivity),
        mul_le_mul_of_nonneg_right dd4 Lp.le,mul_le_mul_of_nonneg_right d24 Lp.le]
    have mesh : (d:ℝ)*(Real.log 400+Real.log d)≤400*(d:ℝ)^4*L := by
      nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<400)) dp.le,
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos dp) dp.le,dd4,d24,mul_le_mul_of_nonneg_left L1 (pow_nonneg dp.le 4)]
    have common : (d:ℝ)^4≤(d:ℝ)^4*L := by simpa using mul_le_mul_of_nonneg_left L1 (pow_nonneg dp.le 4)
    have big : L≤(d:ℝ)^4*L := by simpa using mul_le_mul_of_nonneg_right d4 Lp.le
    nlinarith only [lhs,mesh,mul_le_mul_of_nonneg_right charge Lp.le,
      mul_le_mul_of_nonneg_left (dd4.trans common) Gp,mul_le_mul_of_nonneg_left common Cp,mul_le_mul_of_nonneg_left big expPos,
      big,L1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2000),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ts : (T:ℝ)≤s^2 := by
    have h := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity : 0≤(1/4096)*s^2/d))
    change (T:ℝ)*d≤_ at h
    nlinarith only [h,mul_le_mul_of_nonneg_left d1 (Nat.cast_nonneg (α:=ℝ) T),sq_nonneg s]
  have realCost := (mul_le_mul_of_nonneg_right (mul_le_mul ts (retained_cube_count (by omega) x F s1 l1) (by positivity) (sq_nonneg s))
    (show 0≤2000*Real.exp (-L^2/500) by positivity)).trans price
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_mul (by positivity : 0≤Real.exp (-G*d)),
    ENNReal.ofReal_mul (by positivity : 0≤((T:ℝ)*(retainedCubeIndices x s ℓ F).card)),
    ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) T),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2000),
    ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal realCost

end Capacity.Paper62
