import Capacity.AnnularSeedScale
import Paper62.FirstJump

/-! The independent-increment comparison error at the polynomial initial depth of Lemma 6.2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal Topology
namespace Capacity.Paper62

/-- The radius of volume d lies below the length cutoff in the initialization. At every length
through the initial block the chance charged for disagreement or exceeding the cap is negligible
relative to the cyclic factor. -/
theorem entrance_reference_error {p : ℝ} (hp : 0<p) : ∀ᶠ d : ℕ in atTop,
    ∃ ρ : ℝ, 0<ρ ∧ ρ ≤ 2*unitVolumeRadius d ∧
      ∀ n : ℕ, n ≤ 1+(d^20)^2 → finiteComparisonError d n ρ ≤ ENNReal.ofReal (p/(d:ℝ)^40) := by
  let b := Real.sqrt 3/2
  have bp : 0 ≤ b := by dsimp only [b]; positivity
  have sub : b<1 := by dsimp only [b]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have first := (tendsto_pow_const_mul_const_pow_of_lt_one 121 bp sub).const_mul (4:ℝ)
  have second := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 80).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 2
  have small := (first.add second).eventually (gt_mem_nhds (by simpa using hp : 4*0+2*0<p))
  filter_upwards [small,eventually_ge_atTop 1] with d small hd
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨ρ,rp,hρ⟩ := exists_ball_radius_of_volume hd (M:=(d:ℝ)) dp
  rw [ENNReal.ofReal_natCast] at hρ
  have eq := volume_ball_from_normalized (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius hd 0) rp
  rw [hρ] at eq
  have eq' := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_natCast,ENNReal.toReal_ofReal (pow_nonneg (div_nonneg rp.le (unitVolumeRadius_pos d).le) d)] at eq'
  have two : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n:=d)))
  have cap : ρ ≤ 2*unitVolumeRadius d := by
    apply (div_le_iff₀ (unitVolumeRadius_pos d)).mp
    by_contra! far
    exact ((pow_lt_pow_left₀ far (by norm_num : (0:ℝ)≤2) (by omega : d≠0)).not_ge (eq' ▸ two))
  refine ⟨ρ,rp,cap,?_⟩
  intro n hn
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have d40 := one_le_pow₀ d1 (n:=40)
  have nr : (n:ℝ) ≤ 2*(d:ℝ)^40 := by
    have rr : (n:ℝ) ≤ 1+((d:ℝ)^20)^2 := by exact_mod_cast hn
    rw [← pow_mul] at rr
    change (n:ℝ) ≤ 1+(d:ℝ)^40 at rr
    linarith only [rr,d40]
  have nc : (n.choose 2:ℝ) ≤ 4*(d:ℝ)^80 := by
    have nc : (n.choose 2:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
    nlinarith only [nc,pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) nr 2]
  have pay : 4*(d:ℝ)^80*(b^d*d)+2*(d:ℝ)^40*Real.exp (-(d:ℝ)) ≤ p/(d:ℝ)^40 := by
    apply (le_div_iff₀ (pow_pos dp 40)).mpr
    change 4*((d:ℝ)^121*b^d)+2*((d:ℝ)^80*Real.exp (-(d:ℝ))) < p at small
    linarith only [small]
  unfold finiteComparisonError
  rw [hρ,ENNReal.toReal_natCast]
  have estimate := add_le_add (mul_le_mul_of_nonneg_right nc (mul_nonneg (pow_nonneg bp d) dp.le))
    (mul_le_mul_of_nonneg_right nr (Real.exp_pos (-(d:ℝ))).le)
  apply le_trans _ (ENNReal.ofReal_le_ofReal (estimate.trans pay))
  dsimp only [b]
  simp (disch:=positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_natCast,ENNReal.ofReal_pow,le_refl]

end Capacity.Paper62

