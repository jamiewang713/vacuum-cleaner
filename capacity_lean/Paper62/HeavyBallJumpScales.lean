import Paper62.EntranceTerminalBudget
import Paper62.RouteComparison

/-! The early-jump cutoff at the actual source time on page 23. -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem heavy_ball_jump_scales {α B h : ℝ} (hα : 0<α) (hB : 0≤B) (K : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℝ, 1≤s →
      let γ := 1/(10*((d:ℝ)+B+1))
      let ε := γ/100
      let δ := ε/(10*((d:ℝ)+1))
      let ℓ := s^γ
      (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log ℓ →
      let n := ⌊(1/4096)*s^2/d⌋₊+1
      let b := ⌊Real.sqrt n/30⌋₊
      s≤n ∧ 1≤Real.log s ∧ 0<b ∧ 1.05*unitVolumeRadius d≤ℓ/100 ∧
        4*max (Real.exp (h*d)) (⌈(b:ℝ)^δ⌉₊:ℝ) ≤ ℓ/100 := by
  filter_upwards [entrance_log_scale hα K 3,radius_le_quarter,eventually_ge_atTop 4096,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop h] with d grow rad hd hdim
  have dr : (4096:ℝ)≤d := by exact_mod_cast hd
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have dp := zero_lt_one.trans_le d1
  intro s s1 γ ε δ ℓ cutoff n b
  have sp := zero_lt_one.trans_le s1
  have gp : 0<γ := by dsimp [γ]; positivity
  have g1 : γ≤1 := by dsimp only [γ]; apply (div_le_one (by positivity)).mpr; linarith only [dp,hB]
  have ep : 0<ε := div_pos gp (by norm_num)
  have delta : 0<δ := by dsimp only [δ]; positivity
  have de : δ≤γ/2 := by
    dsimp only [δ,ε]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [gp,mul_pos gp dp]
  have lp : 0<ℓ := Real.rpow_pos_of_pos sp _
  have ls : ℓ≤s := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s1 g1
  have long := grow.trans cutoff
  have d2 : (4096:ℝ)*d≤(d:ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right dr dp.le,mul_le_mul_of_nonneg_right d1 (sq_nonneg (d:ℝ))]
  have big : 4096*(d:ℝ) ≤ ℓ := d2.trans (long.trans (by linarith only [Real.log_le_sub_one_of_pos lp]))
  have nlo : s≤n := by
    have t := Nat.lt_floor_add_one ((1/4096)*s^2/d)
    change (1/4096)*s^2/d < (⌊(1/4096)*s^2/d⌋₊:ℝ)+1 at t
    have bound : s≤(1/4096)*s^2/d := (le_div_iff₀ dp).mpr (by nlinarith only [mul_le_mul_of_nonneg_right (big.trans ls) sp.le])
    dsimp only [n]; push_cast; linarith only [t,bound]
  have hi : (n:ℝ)≤s^2 := by
    have a := Nat.floor_le (by positivity : 0≤(1/4096)*s^2/d)
    have p := (le_div_iff₀ dp).mp a
    have npos := Nat.cast_nonneg (α:=ℝ) ⌊(1/4096)*s^2/d⌋₊
    dsimp only [n]; push_cast
    nlinarith only [p,mul_le_mul_of_nonneg_left d1 npos,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
      (by linarith only [big,dr,ls] : 2≤s) 2]
  have br : (b:ℝ)≤s := (Nat.floor_le (by positivity : 0≤Real.sqrt n/30)).trans
    (by linarith only [Real.sqrt_le_iff.mpr ⟨sp.le,hi⟩,sp])
  have bpos : 0<b := by
    apply Nat.floor_pos.mpr
    have root := (Real.le_sqrt (by norm_num : (0:ℝ)≤30) (Nat.cast_nonneg n)).mpr
      (by linarith only [big,ls,nlo,dr] : 30^2≤(n:ℝ))
    linarith only [root]
  have power : (b:ℝ)^δ≤Real.sqrt ℓ := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) br delta.le).trans
    rw [Real.sqrt_eq_rpow,show ℓ=s^γ by rfl,← Real.rpow_mul sp.le]
    exact Real.rpow_le_rpow_of_exponent_le s1 (by linarith only [de])
  have root : 1000≤Real.sqrt ℓ := (Real.le_sqrt (by norm_num) lp.le).mpr (by linarith only [big,dr])
  have pay : 400*(Real.sqrt ℓ+1) ≤ ℓ := by
    nlinarith only [mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg ℓ),Real.sq_sqrt lp.le,root]
  have floor := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) b) δ)
  have old : 400*Real.exp (h*d)≤ℓ := by
    apply (Real.log_le_log_iff (by positivity) lp).mp
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
    nlinarith only [long,mul_le_mul_of_nonneg_right hdim dp.le,mul_le_mul_of_nonneg_right dr (sq_nonneg (d:ℝ)),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<400),le_self_pow₀ d1 (by decide : 2≠0),dr]
  have ad : Real.sqrt d≤d := Real.sqrt_le_iff.mpr ⟨dp.le,le_self_pow₀ d1 (by decide : 2≠0)⟩
  have loglo := Real.log_le_log lp ls
  refine ⟨nlo,by linarith only [long,loglo,d2,dr],bpos,by linarith only [ad,rad,big,dr],?_⟩
  rcases le_total (Real.exp (h*d)) (⌈(b:ℝ)^δ⌉₊:ℝ) with le | le
  · rw [max_eq_right le]; linarith only [floor,power,pay]
  · rw [max_eq_left le]; linarith only [old]

end Capacity.Paper62
