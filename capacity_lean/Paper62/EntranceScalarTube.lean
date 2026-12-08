import Capacity.BrownianDriftStrip
import Capacity.BrownianConfinementLower

/-! One-dimensional Brownian confinement about a line, at the coordinate width of the terminal entrance tube. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity.Paper62

theorem entrance_scalar_tube.{u} {κ M : ℝ} (width : 0 < κ) (drift : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      {X : ℝ≥0 → Ω → ℝ}, IsBrownianReal X P → (∀ t, Measurable (X t)) →
      (∀ w, Continuous (fun t => X t w)) → ∀ a : ℝ, |a| ≤ M →
      Real.exp (-C*(d:ℝ)^3) ≤ P.real {w | ∀ t : ℝ≥0, t ≤ 1 → |X t w-a*t| < κ/(d*Real.sqrt d)} := by
  let L := 100/κ^2+1
  let D := M*κ+M^2/2
  let C := 1+D+L*Real.log 16
  have logp := Real.log_pos (by norm_num : (1:ℝ)<16)
  have Lp : 0 < L := by dsimp only [L]; positivity
  have Dp : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro d hd Ω _ P X hX mX cX a ha
  let := hX.isGaussianProcess.isProbabilityMeasure
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have ds := Real.sqrt_pos.mpr dp
  have ds1 := Real.one_le_sqrt.mpr d1
  let b := κ/(d*Real.sqrt d)
  let Δ := Real.toNNReal ((b/10)^2)
  have bp : 0 < b := by dsimp only [b]; positivity
  have small : b ≤ κ := div_le_self width.le (one_le_mul_of_one_le_of_one_le d1 ds1)
  have dc : (Δ:ℝ)=(b/10)^2 := Real.coe_toNNReal _ (sq_nonneg _)
  have Δp : 0 < Δ := by rw [← NNReal.coe_pos,dc]; positivity
  have root : Real.sqrt (Δ:ℝ)=b/10 := by rw [dc,Real.sqrt_sq (by positivity)]
  let n := ⌈1/(Δ:ℝ)⌉₊
  have dur : 1 ≤ (n:ℝ≥0)*Δ := by
    change (1:ℝ) ≤ (n:ℝ)*(Δ:ℝ)
    exact (div_le_iff₀ (show 0<(Δ:ℝ) from Δp)).mp (Nat.le_ceil _)
  have inv : 1/(Δ:ℝ) = 100/κ^2*(d:ℝ)^3 := by
    rw [dc]; dsimp only [b]; field_simp; nlinarith only [Real.sq_sqrt dp.le]
  have d3 : 1 ≤ (d:ℝ)^3 := one_le_pow₀ d1
  have count : (n:ℝ) ≤ L*(d:ℝ)^3 := by
    have rnd := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/(Δ:ℝ))
    change (n:ℝ) < _ at rnd
    rw [inv] at rnd
    dsimp only [L]; linarith
  let Q := P.tilted (fun w => a*X 1 w)
  let Y (t : ℝ≥0) (w : Ω) := X t w-a*(min t 1:ℝ≥0)
  have hY : IsBrownianReal Y Q := brownian_endpoint_tilt hX a 1
  have mY t : Measurable (Y t) := (mX t).sub_const _
  have cY w : Continuous (fun t => Y t w) := (cX w).sub (continuous_const.mul
    (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  let := hY.isGaussianProcess.isProbabilityMeasure
  let E := {w | ∀ t : ℝ≥0, t ≤ 1 → |X t w-a*t| < b}
  have centered : (1/16:ℝ)^n ≤ Q.real E := by
    apply (brownian_recentering_blocks_lower hY mY cY Δp 0 n).trans
    apply ENNReal.toReal_mono (measure_ne_top Q _)
    apply measure_mono_ae
    filter_upwards [hY.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w zero
    intro good t ht
    have h := (brownianRecenteringBlocks_geometry (show |(0:ℝ)| ≤ Real.sqrt (Δ:ℝ) by rw [abs_zero]; positivity) zero good).2 t ⟨bot_le,ht.trans dur⟩
    simpa only [zero_add,Y,min_eq_left ht] using h.trans_lt (by rw [root]; linarith : 5*Real.sqrt (Δ:ℝ) < b)
  have price : Q.real E ≤ Real.exp D*P.real E := by
    apply tilted_probability_le _ _ (Real.exp_pos _).le
    intro w hw
    have bound := (hw 1 le_rfl).le
    change |X 1 w-a*(1:ℝ≥0)| ≤ b at bound
    simp only [NNReal.coe_one,mul_one] at bound
    have mg : (∫ z, Real.exp (a*X 1 z) ∂P) = Real.exp (a^2/2) := by
      simpa [mgf] using mgf_gaussianReal (hX.toIsPreBrownianReal.hasLaw_eval 1).map_eq a
    rw [mg,← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have prod := (le_abs_self (a*(X 1 w-a))).trans ((abs_mul ..).le.trans
      (mul_le_mul ha (bound.trans small) (abs_nonneg _) drift))
    dsimp only [D]
    nlinarith only [prod,pow_le_pow_left₀ (abs_nonneg _) ha 2,sq_abs a]
  have pow : (1/16:ℝ)^n = Real.exp (-((n:ℝ)*Real.log 16)) := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num)]; simp
  rw [pow] at centered
  apply le_of_mul_le_mul_left (a:=Real.exp D) _ (Real.exp_pos D)
  apply le_trans _ (centered.trans price)
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  dsimp only [C]
  nlinarith only [mul_le_mul_of_nonneg_right count logp.le,
    mul_le_mul_of_nonneg_left d3 Dp, d3]

end Capacity.Paper62
