import Paper62.InductionBlockScales

/-! Absorbing the accumulated joins and the physical Brownian clock windows. -/
noncomputable section
open Filter Topology
namespace Capacity.Paper62

/-- Rounding the block length down loses at most a factor of two and gives
the corresponding upper bound on the number of full blocks. -/
theorem fixed_grid_geometry {n : ℕ} (np : 0 < n) :
    let x := Real.log n
    let b : ℕ := 2^⌊(3/4)*(x/Real.log 2)⌋₊
    (b:ℝ) ≤ Real.exp (0.75*x) ∧ Real.exp (0.75*x) ≤ 2*b ∧
      ((n/b:ℕ):ℝ) ≤ 2*Real.exp (0.25*x) := by
  intro x b
  have xp : 0 ≤ x := Real.log_nonneg (by exact_mod_cast np)
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  let y := (3/4)*(x/Real.log 2)
  have eq : y*Real.log 2=0.75*x := by dsimp [y]; field_simp; ring
  have logb : Real.log (b:ℝ)=(⌊y⌋₊:ℝ)*Real.log 2 := by dsimp only [b,y]; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have bp : 0 < (b:ℝ) := by dsimp [b]; positivity
  have upper : (b:ℝ) ≤ Real.exp (0.75*x) := by
    rw [← Real.log_le_iff_le_exp bp,logb,← eq]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by dsimp [y]; positivity)) lp.le
  have lower : Real.exp (0.75*x) ≤ 2*b := by
    rw [← Real.le_log_iff_exp_le (by positivity),Real.log_mul (by norm_num) bp.ne',logb,← eq]
    linarith only [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one y) lp]
  refine ⟨upper,lower,?_⟩
  apply le_of_mul_le_mul_right _ (Real.exp_pos (0.75*x))
  calc
    _ ≤ ((n/b:ℕ):ℝ)*(2*b) := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg _)
    _ = 2*((n/b:ℕ)*b:ℕ) := by push_cast; ring
    _ ≤ 2*(n:ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_mul_le_self ..)) (by norm_num)
    _ = _ := by rw [mul_assoc,← Real.exp_add,show 0.25*x+0.75*x=x by ring,Real.exp_log (Nat.cast_pos.mpr np)]

/-- The raw spatial comparison through n is already at most n^0.45 with the
coefficient of the rounded block. All horizons above the base are included. -/
theorem fixed_grid_spatial_budget {α : ℝ} (hα : 0 < α) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
      let z := Real.log (2*(n:ℝ))
      let b : ℕ := 2^⌊(3/4)*(Real.log n/Real.log 2)⌋₊
      let k := n/b
      let L := 160000*(d:ℝ)^4*b*z^9
      ∀ {a V : ℝ}, a ≤ 1/500 → V ≤ 0.16*d*b →
        k*(n:ℝ)^a+100*(d:ℝ)^2*Real.sqrt b*z^3+
        1024*Real.exp 1*Real.sqrt ((25*L*Real.sqrt k*z+V)*z^2) ≤ (n:ℝ)^((0.45):ℝ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 (1/80)
    (by norm_num)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/(10^10))))
  filter_upwards [free_window_log_size hα (max 0 T) (le_max_left ..),eventually_ge_atTop 1] with d size hd
  intro n hn z b k L a V ha hV
  let x := Real.log n
  have sz := size n hn
  change _ ≤ x at sz
  have sf := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ d+1 by linarith [Nat.cast_nonneg (α:=ℝ) d]) (show 0 ≤ 1000*(1+max 0 T) by positivity)
  have dx : (d:ℝ) ≤ x := by nlinarith only [sz,mul_nonneg (le_max_left 0 T) (show 0 ≤ (d:ℝ)+1 by positivity),Nat.cast_nonneg (α:=ℝ) d]
  have x1 : 1 ≤ x := by nlinarith only [sz,sf,le_max_left 0 T]
  have tx : T ≤ x := by nlinarith only [sz,sf,le_max_right 0 T,le_max_left 0 T]
  have np : 0 < n := (Nat.zero_le _).trans_lt hn
  have xp : 0 ≤ x := by linarith
  have logz : z=Real.log 2+x := Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr np.ne')
  have zpos : 0 ≤ z := by rw [logz]; linarith [Real.log_two_gt_d9]
  have zx : z ≤ 2*x := by rw [logz]; linarith [Real.log_two_lt_d9]
  let e (c : ℝ) := Real.exp (c*x)
  have epos (c : ℝ) : 0 < e c := Real.exp_pos _
  have inc {v w : ℝ} (h : v ≤ w) : e v ≤ e w := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h xp)
  have prod (v w : ℝ) : e v*e w = e (v+w) := by dsimp only [e]; rw [← Real.exp_add,add_mul]
  have epow (v : ℝ) : (e v)^2=e (2*v) := by rw [sq,prod]; congr 1; ring
  obtain ⟨bs,_,ks⟩ := fixed_grid_geometry np
  change (b:ℝ) ≤ e 0.75 at bs
  change (k:ℝ) ≤ 2*e 0.25 at ks
  have sb : Real.sqrt b ≤ e 0.375 := (Real.sqrt_le_left (epos _).le).mpr (by rw [epow,show (2:ℝ)*0.375=0.75 by norm_num]; exact bs)
  have sk : Real.sqrt k ≤ 2*e 0.125 := (Real.sqrt_le_left (by positivity [epos 0.125])).mpr (by
    rw [mul_pow,epow]; nlinarith only [ks,epos 0.25,show (2:ℝ)*0.125=0.25 by norm_num])
  have ar : (n:ℝ)^a ≤ e (1/500) := by rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr np),mul_comm]; exact inc ha
  have j₁ : (k:ℝ)*(n:ℝ)^a ≤ 2*e 0.4375 := by
    apply (mul_le_mul ks ar (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity [epos 0.25])).trans
    rw [mul_assoc,prod]; gcongr; apply inc; norm_num
  have j₂ : 100*(d:ℝ)^2*Real.sqrt b*z^3 ≤ 800*x^5*e 0.4375 := by
    calc
      _ ≤ 100*x^2*e 0.4375*(2*x)^3 := by gcongr; exact sb.trans (inc (by norm_num))
      _ = _ := by ring
  have clock : 25*L*Real.sqrt k*z*z^2 ≤ 32768000000*x^16*e 0.875 := by
    dsimp only [L]
    calc
      _ ≤ 25*(160000*x^4*e 0.75*(2*x)^9)*(2*e 0.125)*(2*x)*(2*x)^2 := by gcongr
      _ = 32768000000*x^16*(e 0.75*e 0.125) := by ring
      _ = _ := by rw [prod]; norm_num
  have variance : V*z^2 ≤ x^16*e 0.875 := by
    apply (mul_le_mul_of_nonneg_right hV (sq_nonneg _)).trans
    calc
      _ ≤ 0.16*x*e 0.875*(2*x)^2 := by gcongr; exact bs.trans (inc (by norm_num))
      _ = 0.64*x^3*e 0.875 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (epos _).le
        have grow : x^3 ≤ x^16 := pow_le_pow_right₀ x1 (by norm_num)
        nlinarith only [grow,pow_nonneg xp 3]
  have spatial : Real.sqrt ((25*L*Real.sqrt k*z+V)*z^2) ≤ 1000000*x^8*e 0.4375 := by
    apply (Real.sqrt_le_left (by positivity [epos 0.4375])).mpr
    rw [add_mul,mul_pow,mul_pow,epow,← pow_mul]
    norm_num1
    nlinarith only [clock,variance,mul_nonneg (pow_nonneg xp 16) (epos 0.875).le]
  have e1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have fifty := mul_le_mul (mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ)≤1024)) spatial
    (Real.sqrt_nonneg _) (by norm_num)
  have cost : (10:ℝ)^10*x^8 ≤ e (1/80) := by
    have h := hT x tx
    change x^(8:ℝ)*Real.exp (-(1/80)*x) < 1/10^10 at h
    rw [show (8:ℝ)=(8:ℕ) by norm_num,Real.rpow_natCast,neg_mul,Real.exp_neg,← div_eq_mul_inv] at h
    have hh := (div_lt_iff₀ (Real.exp_pos _)).mp h
    dsimp only [e]; linarith
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr np) (0.45:ℝ),mul_comm (Real.log n) (0.45:ℝ)]
  change _ ≤ e 0.45
  calc
    _ ≤ (10:ℝ)^10*x^8*e 0.4375 := by
      have x5 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ x1 (by norm_num : 5≤8)) (epos 0.4375).le
      have one := mul_le_mul_of_nonneg_right (one_le_pow₀ x1 (n:=8)) (epos 0.4375).le
      nlinarith only [j₁,j₂,fifty,x5,one,mul_nonneg (pow_nonneg xp 8) (epos 0.4375).le]
    _ ≤ e (1/80)*e 0.4375 := mul_le_mul_of_nonneg_right cost (epos _).le
    _ = _ := by rw [prod]; norm_num

end Capacity.Paper62
