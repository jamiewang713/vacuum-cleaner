import Paper62.FreeWindowScales
import Paper62.InductionJoinMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The two rounded powers of two used for the block and leaf in (5.2). -/
noncomputable section
open Filter
namespace Capacity.Paper62

theorem induction_block_scales {d n : ℕ} (hd : 0 < d)
    (big : 10^12*((d:ℝ)+1) ≤ Real.log n) :
    let x := Real.log n
    let y := Real.log (2*(n:ℝ))
    let e := ⌊(3/4)*(x/Real.log 2)⌋₊
    let l := ⌊(1/16)*(x/Real.log 2)⌋₊
    let b : ℕ := 2^e
    let h : ℕ := 2^l
    l ≤ e ∧ b ≤ n ∧ (e:ℝ) ≤ 2*x ∧ 0.05*x ≤ Real.log h ∧
      (h:ℝ)^2 ≤ Real.sqrt b ∧ (n:ℝ)^(1/500:ℝ) ≤ Real.sqrt h ∧
      26*unitVolumeRadius d*y^2 ≤ Real.sqrt h ∧ 4*x^2 ≤ h := by
  intro x y e l b h
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have large : 10^12*((d:ℝ)+1) ≤ x := big
  have xl : 10^12 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have np : 0 < (n:ℝ) := by
    rcases Nat.eq_zero_or_pos n with eq | pos
    · simp [eq,x] at xp
    · exact Nat.cast_pos.mpr pos
  have logp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have loglo : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have loghi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have ex : 0 ≤ (3/4:ℝ)*(x/Real.log 2) := by positivity
  have lx : 0 ≤ (1/16:ℝ)*(x/Real.log 2) := by positivity
  have floor (c : ℝ) (nonneg : 0 ≤ c*(x/Real.log 2)) :
      let i := ⌊c*(x/Real.log 2)⌋₊
      (i:ℝ)*Real.log 2 ≤ c*x ∧ c*x < ((i:ℝ)+1)*Real.log 2 := by
    intro i
    have id : c*(x/Real.log 2)*Real.log 2 = c*x := by field_simp
    constructor
    · exact (mul_le_mul_of_nonneg_right (Nat.floor_le nonneg) logp.le).trans_eq id
    · rw [← id]
      exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) logp
  obtain ⟨elo,ehi⟩ := floor (3/4) ex
  obtain ⟨llo,lhi⟩ := floor (1/16) lx
  change (e:ℝ)*_ ≤ _ at elo
  change _ < ((e:ℝ)+1)*_ at ehi
  change (l:ℝ)*_ ≤ _ at llo
  change _ < ((l:ℝ)+1)*_ at lhi
  have logs (i : ℕ) : Real.log ((2^i:ℕ):ℝ) = i*Real.log 2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have bp : 0 < (b:ℝ) := by dsimp [b]; positivity
  have hp : 0 < (h:ℝ) := by dsimp [h]; positivity
  have blog := logs e
  have hlog := logs l
  change Real.log (b:ℝ) = _ at blog
  change Real.log (h:ℝ) = _ at hlog
  have logH : 0.05*x ≤ Real.log h := by rw [hlog]; linarith
  have sqH : (h:ℝ)^2 ≤ Real.sqrt b := by
    apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr bp)).mp
    rw [Real.log_pow,Real.log_sqrt bp.le,hlog,blog]
    linarith
  have expRoom : Real.exp (x/40) ≤ Real.sqrt h := by
    rw [← Real.le_log_iff_exp_le (Real.sqrt_pos.mpr hp),Real.log_sqrt hp.le]
    linarith
  have ref : unitVolumeRadius d ≤ x := by
    have ad := normalized_ball_radius_upper hd (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius hd 0)
    have root : Real.sqrt d ≤ d := Real.sqrt_le_self_iff.mpr (Or.inr dp)
    linarith
  have ybounds : 0 ≤ y ∧ y ≤ 2*x := by
    dsimp only [y]; rw [Real.log_mul (by norm_num) np.ne']; change 0 ≤ Real.log 2+x ∧ _ ≤ _
    constructor <;> linarith
  have poly := Real.pow_div_factorial_le_exp (x/40) (by positivity) 4
  norm_num at poly
  have enough : 104*x^3 ≤ Real.exp (x/40) := by
    nlinarith only [poly,mul_nonneg (show 0 ≤ x-10^12 by linarith) (pow_nonneg xp.le 3),pow_nonneg xp.le 3]
  refine ⟨Nat.floor_mono ?_,?_,?_,logH,sqH,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg xp.le logp.le)
  · exact_mod_cast (Real.log_le_log_iff bp np).mp (show Real.log b ≤ Real.log n by
      rw [blog]; change _ ≤ x; linarith)
  · nlinarith only [elo,mul_le_mul_of_nonneg_left loglo (Nat.cast_nonneg (α:=ℝ) e),xp.le]
  · rw [Real.rpow_def_of_pos np]
    apply (Real.exp_le_exp.mpr ?_).trans expRoom
    change x*(1/500) ≤ x/40
    linarith
  · apply le_trans _ (enough.trans expRoom)
    have cost := mul_le_mul ref (pow_le_pow_left₀ ybounds.1 ybounds.2 2) (sq_nonneg _) xp.le
    nlinarith only [cost]
  · have h₁ : 1 ≤ (h:ℝ) := by exact_mod_cast (show 0 < h by dsimp [h]; positivity)
    apply le_trans _ ((enough.trans expRoom).trans (Real.sqrt_le_self_iff.mpr (Or.inr h₁)))
    nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) (sq_nonneg x),sq_nonneg x]

end Capacity.Paper62
