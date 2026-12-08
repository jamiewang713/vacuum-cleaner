import Paper62.EntranceDepthClocks
import Paper62.EntranceComparisonLaw

/-! Numerical specialization of the uniform segment comparison at doubled and terminal depths. -/
noncomputable section
open Filter MeasureTheory
namespace Capacity.Paper62

theorem entranceComparison_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
    {n T : ℕ} {r R e E : ℝ} (cmp : entranceComparison μ cfg n T r e) (size : r≤R) (loss : e≤E) :
    entranceComparison μ cfg n T R E := by
  obtain ⟨σ,band,M,prob,stream,br,ind,cost⟩ := cmp
  refine ⟨σ,band,M,prob,stream,br,ind,?_⟩
  apply le_trans (measureReal_mono _ (measure_ne_top M _)) (cost.trans loss)
  rintro w ⟨j,hj,far⟩
  exact ⟨j,hj,size.trans_lt far⟩

private theorem scaled_power {r x L F : ℝ} (rp : 0<r) (xp : 0≤x) (L1 : 1≤L) (Fp : 0<F)
    (size : x≤L*r^2) (gain : L*F≤r^(0.02:ℝ)) : x^(0.49:ℝ) ≤ r/F := by
  calc
    _ ≤ (L*r^2)^(0.49:ℝ) := Real.rpow_le_rpow xp size (by norm_num)
    _ = L^(0.49:ℝ)*r^(0.98:ℝ) := by
      rw [Real.mul_rpow (zero_le_one.trans L1) (sq_nonneg _),← Real.rpow_natCast r 2,← Real.rpow_mul rp.le]
      norm_num
    _ ≤ L*r^(0.98:ℝ) := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (0.49:ℝ)≤1)).trans_eq (Real.rpow_one _)) (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ Fp).mpr
      have h := mul_le_mul_of_nonneg_right gain (Real.rpow_nonneg rp.le (0.98:ℝ))
      rw [← Real.rpow_add rp,show (0.02:ℝ)+0.98=1 by norm_num,Real.rpow_one] at h
      linarith only [h]

theorem entrance_tolerances (K : ℝ) (hK : 1≤K) : ∀ᶠ d : ℕ in atTop, ∀ a : ℕ, d^20≤a →
    (∀ m : ℕ, m≤1+4*a^2 → (m:ℝ)^(0.49:ℝ) ≤ (a:ℝ)/100) ∧
    ∀ s : ℝ, (d:ℝ)^100≤s → s < 200*K^2*d*(a:ℝ) →
      (⌈s^2⌉₊:ℝ)^(0.49:ℝ) ≤ (a:ℝ)/16 ∧ 2*s ≤ (a:ℝ)^2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max ((500:ℝ)^50) (6400*K^2)),
    eventually_ge_atTop 2] with d threshold large
  intro a ha
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr (by omega)
  have d1 : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have da : (d:ℝ)≤a := (le_self_pow₀ d1 (by decide : 20≠0)).trans (by exact_mod_cast ha)
  have a1 := d1.trans da
  have ap := dp.trans_le da
  have dim := (le_max_right ..).trans threshold
  have kp := zero_lt_one.trans_le hK
  constructor
  · intro m hm
    apply scaled_power ap (Nat.cast_nonneg m) (L:=5) (by norm_num) (by norm_num)
    · have h : (m:ℝ)≤1+4*(a:ℝ)^2 := by exact_mod_cast hm
      linarith only [h,one_le_pow₀ a1 (n:=2)]
    · have h := Real.rpow_le_rpow (by positivity : (0:ℝ)≤500^50)
        (((le_max_left ..).trans threshold).trans da) (by norm_num : (0:ℝ)≤0.02)
      rw [← Real.rpow_natCast (500:ℝ) 50,← Real.rpow_mul (by norm_num)] at h
      norm_num at h ⊢
      exact h
  · intro s huge ur
    have ds := (le_self_pow₀ d1 (by decide : 100≠0)).trans huge
    have s1 := d1.trans ds
    have sp := dp.trans_le ds
    have g := Real.rpow_le_rpow (pow_nonneg dp.le 100) huge (by norm_num : (0:ℝ)≤0.02)
    rw [← Real.rpow_natCast (d:ℝ) 100,← Real.rpow_mul dp.le] at g
    norm_num at g
    have m := Nat.ceil_lt_add_one (sq_nonneg s)
    have sq : 1 ≤ s^2 := one_le_pow₀ s1
    have dt : (d:ℝ)^2≤a := (pow_le_pow_right₀ d1 (by decide : 2≤20)).trans (by exact_mod_cast ha)
    have enough := mul_le_mul_of_nonneg_right dim dp.le
    have den : 0<3200*K^2*d := by positivity
    constructor
    · apply (scaled_power sp (Nat.cast_nonneg _) (L:=2) (by norm_num) den
        (by linarith only [m,sq]) (by nlinarith only [g,enough])).trans
      rw [div_le_div_iff₀ den (by norm_num : (0:ℝ)<16)]
      linarith only [ur]
    · nlinarith only [ur,mul_le_mul_of_nonneg_right (enough.trans (by nlinarith only [dt] : (d:ℝ)*(d:ℝ)≤a)) ap.le,
        mul_nonneg (mul_nonneg (sq_nonneg K) dp.le) ap.le]

end Capacity.Paper62

