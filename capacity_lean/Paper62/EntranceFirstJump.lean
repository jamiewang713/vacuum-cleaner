import Paper62.RouteComparison
import Capacity.FirstJumpLawDensity928
import Capacity.PoissonDirectionalMoments

/-! The absolute first-jump probability for the normal strip [12,13] on page 21. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal Pointwise
namespace Capacity.Paper62

/-- The central strip occupies an absolute amount of Lebesgue volume inside the unit-volume ball. -/
private theorem central_strip_volume {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 2 ≤ d)
    (upper : unitVolumeRadius d ≤ Real.sqrt d/4) {e : Space d} (unit : ‖e‖=1) :
    ENNReal.ofReal (1/8:ℝ) ≤ volume (ball (0:Space d) (unitVolumeRadius d) ∩ {x | |inner ℝ e x| ≤ 1/2}) := by
  let ν := poissonFirstJumpLaw μ cfg
  let := hp.firstJumpLaw_probability
  let r := unitVolumeRadius d
  let A := ball (0:Space d) r ∩ {x | |inner ℝ e x| ≤ 1/2}
  let E := {x : Space d | (1/4:ℝ) ≤ (inner ℝ e x)^2}
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have vol := volume_ball_unitVolumeRadius (by omega : 0<d) (0:Space d)
  have moment := hp.firstJump_norm_moment_upper (by omega) (unitVolumeRadius_pos d) vol hd
  rw [← hp.firstJump_directional_second_moment hd unit] at moment
  change (d:ℝ)*(∫ x, (inner ℝ e x)^2 ∂ν) ≤ 2*(unitVolumeRadius d)^2 at moment
  have second : (∫ x, (inner ℝ e x)^2 ∂ν) ≤ 1/8 := by
    apply le_of_mul_le_mul_left (a:=(d:ℝ)) _ dp
    nlinarith only [moment,pow_le_pow_left₀ (unitVolumeRadius_pos d).le upper 2,Real.sq_sqrt dp.le]
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν (fun x => sq_nonneg (inner ℝ e x)))
    (hp.integrable_firstJump_inner_pow (by omega) hd e) (1/4:ℝ)
  have small : ν.real E ≤ 1/2 := by
    change 1/4*ν.real E ≤ ∫ x, (inner ℝ e x)^2 ∂ν at mark
    linarith only [mark,second]
  have tail : ν.real (ball (0:Space d) r)ᶜ ≤ 3/8 := by
    rw [Measure.real,hp.firstJumpLaw_tail (by omega),vol,ENNReal.toReal_one,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    linarith [Real.exp_neg_one_lt_d9]
  have cover : (univ : Set (Space d)) ⊆ A ∪ E ∪ (ball 0 r)ᶜ := by
    intro x _
    by_cases hr : x ∈ ball 0 r
    · by_cases he : |inner ℝ e x| ≤ 1/2
      · exact Or.inl (Or.inl ⟨hr,he⟩)
      · exact Or.inl (Or.inr (by
          change (1/4:ℝ) ≤ (inner ℝ e x)^2
          have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (le_of_not_ge he) 2
          rwa [sq_abs,show (1/2:ℝ)^2=1/4 by norm_num] at v))
    · exact Or.inr hr
  have all := (measureReal_mono (μ:=ν) cover (measure_ne_top ν _)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at all
  have mass : (1/8:ℝ) ≤ ν.real A := by linarith only [all,measureReal_union_le (μ:=ν) A E,tail,small]
  apply le_trans _ (Measure.le_iff'.mp (hp.firstJumpLaw_le_volume (by omega)) A)
  exact (ENNReal.ofReal_le_ofReal mass).trans_eq (ENNReal.ofReal_toReal (measure_ne_top ν A))

/-- Shrinking a central strip and translating it along the normal gives the required unit-width
strip while losing only a dimension-independent volume factor. -/
private theorem shifted_strip_volume {d : ℕ} (hd : 10000 ≤ d) {e : Space d} (unit : ‖e‖=1)
    (A : Set (Space d)) (inside : A ⊆ ball (0:Space d) (unitVolumeRadius d) ∩ {x | |inner ℝ e x| ≤ 1/2}) :
    ENNReal.ofReal (Real.exp (-10000))*volume A ≤ volume
      (ball (0:Space d) (unitVolumeRadius d) ∩ {x | inner ℝ e x ∈ Icc 12 13}) := by
  let r := unitVolumeRadius d
  let k := (1+10000/(d:ℝ))⁻¹
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have big : (10000:ℝ) ≤ d := by exact_mod_cast hd
  have rp := unitVolumeRadius_pos d
  have kp : 0 < k := by dsimp only [k]; positivity
  have k1 : k ≤ 1 := by dsimp only [k]; apply inv_le_one_of_one_le₀; linarith [show (0:ℝ)≤10000/d by positivity]
  have kpow : Real.exp (-10000) ≤ k^d := by
    rw [Real.exp_neg]; dsimp only [k]; rw [inv_pow]
    apply inv_anti₀ (by positivity)
    have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+10000/d)
      (by linarith only [Real.add_one_le_exp (10000/(d:ℝ))] : 1+10000/(d:ℝ) ≤ Real.exp (10000/d)) d
    rwa [← Real.exp_nat_mul,mul_div_cancel₀ _ dp.ne'] at h
  have enough : 195 ≤ (1-k)*r^2 := by
    have rk := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt d/5) (unitVolumeRadius_ge_sqrt_div_five (by omega : 0<d)) 2
    have rbig : (d:ℝ) ≤ 25*r^2 := by dsimp only [r]; nlinarith only [rk,Real.sq_sqrt dp.le]
    have eq : 1-k = 10000/((d:ℝ)+10000) := by dsimp only [k]; field_simp; ring
    rw [eq,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [rbig,big]
  let B := ball (0:Space d) r ∩ {x | inner ℝ e x ∈ Icc 12 13}
  let v := (12.5:ℝ) • e
  have incl : (fun x => v+x) '' (k • A) ⊆ B := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨rad,proj⟩ := inside hx
    have normx := mem_ball_zero_iff.mp rad
    change |inner ℝ e x| ≤ 1/2 at proj
    obtain ⟨lo,hi⟩ := abs_le.mp proj
    have hi' := mul_le_mul_of_nonneg_left hi kp.le
    have lo' := mul_le_mul_of_nonneg_left lo kp.le
    constructor
    · apply mem_ball_zero_iff.mpr
      have sq := norm_add_sq_real v (k • x)
      simp only [v,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos kp,abs_of_pos (by norm_num : (0:ℝ)<12.5),unit,mul_one] at sq
      have hrad := pow_lt_pow_left₀ normx (norm_nonneg x) (by decide : 2≠0)
      have sqk := mul_le_mul_of_nonneg_left k1 kp.le
      have cut := mul_le_mul_of_nonneg_right sqk (sq_nonneg r)
      have strict := mul_lt_mul_of_pos_left hrad (sq_pos_of_pos kp)
      change 195 ≤ (1-k)*(unitVolumeRadius d)^2 at enough
      dsimp only [r] at cut ⊢
      apply lt_of_pow_lt_pow_left₀ 2 rp.le
      dsimp only [v]
      nlinarith only [sq,strict,cut,enough,hi',k1]
    · change inner ℝ e (v+k • x) ∈ Icc 12 13
      simp only [v,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
      constructor <;> linarith only [lo',hi',k1]
  have m := measure_mono (μ:=volume) incl
  rw [image_add_left,measure_preimage_add,Measure.addHaar_smul_of_nonneg volume kp.le,finrank_euclideanSpace_fin] at m
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal kpow) le_rfl).trans m

theorem entrance_first_jump.{u} : ∃ p : ℝ, 0 < p ∧ ∀ᶠ d : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg →
    ∀ e : Space d, ‖e‖=1 → ENNReal.ofReal p ≤ poissonFirstJumpLaw μ cfg
      (ball (0:Space d) (unitVolumeRadius d) ∩ {x | inner ℝ e x ∈ Icc 12 13}) := by
  refine ⟨Real.exp (-1)*Real.exp (-10000)*(1/8),by positivity,?_⟩
  filter_upwards [radius_le_quarter,eventually_ge_atTop 10000] with d upper hd
  intro Ω _ μ cfg hp e unit
  let r := unitVolumeRadius d
  let A := ball (0:Space d) r ∩ {x | |inner ℝ e x| ≤ 1/2}
  let B := ball (0:Space d) r ∩ {x | inner ℝ e x ∈ Icc 12 13}
  have positive : 0<d := by omega
  have mB : MeasurableSet B := measurableSet_ball.inter (measurableSet_Icc.preimage
    (show Measurable (fun x : Space d => inner ℝ e x) by fun_prop))
  have measureB := (mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (-10000)))) (central_strip_volume hp (by omega) upper unit)).trans
    (shifted_strip_volume hd unit A Subset.rfl)
  have one : unitBallCoefficient d*r^d=1 := by rw [show r=unitVolumeRadius d from rfl,unitVolumeRadius_pow positive,mul_inv_cancel₀ (unitBallCoefficient_pos d).ne']
  change _ ≤ poissonFirstJumpLaw μ cfg B
  rw [hp.firstJumpLaw_eq_withDensity928 positive,withDensity_apply _ mB,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
  apply (mul_le_mul' le_rfl measureB).trans
  rw [← setLIntegral_const]
  apply setLIntegral_mono' mB
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have bound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hx.1).le d)
    (unitBallCoefficient_nonneg d)
  linarith only [one,bound]

end Capacity.Paper62

