import Paper62.EntranceScalarTube
import Paper62.SlabDiffusion
import Capacity.OpportunityLocality

/-! The terminal Brownian tube in Lemma 6.2, including its dimension-four cost. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity.Paper62

private theorem terminal_unit_tube.{u} {κ M : ℝ} (width : 0 < κ) (reach : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 0 < d → ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      {B : ℝ≥0 → Ω → Space d}, StandardBrownianMotion B P → (∀ w, Continuous (fun t => B t w)) →
      ∀ y : Space d, ‖y‖ ≤ M →
        Real.exp (-C*(d:ℝ)^4) ≤ P.real {w | ∀ t : ℝ≥0, t ≤ 1 → ‖B t w-(t:ℝ) • y‖ ≤ κ/d} := by
  obtain ⟨C,hC,tube⟩ := entrance_scalar_tube.{u} width reach
  refine ⟨C,hC,?_⟩
  intro d hd Ω _ P B hB cB y hy
  let := hB.gaussian.isProbabilityMeasure
  let X (i : Fin d) (t : ℝ≥0) (w : Ω) := B t w i
  let b := κ/(d*Real.sqrt d)
  let E (i : Fin d) := {w | ∀ t : ℝ≥0, t ≤ 1 → |X i t w-y i*t| < b}
  have fam := brownian_family_of_euclidean hB.gaussian hB.mean hB.covariance hB.continuous_paths
  have mX (i : Fin d) t : Measurable (X i t) := (EuclideanSpace.proj i).continuous.measurable.comp (hB.measurable t)
  have cX (i : Fin d) w : Continuous (fun t => X i t w) := (EuclideanSpace.proj i).continuous.comp (cB w)
  have mE (i : Fin d) : MeasurableSet[MeasurableSpace.comap (fun w t => X i t w) inferInstance] (E i) := by
    let := MeasurableSpace.comap (fun w t => X i t w) inferInstance
    let Y (t : ℝ≥0) (w : Ω) := X i t w-y i*t
    have cY w : Continuous fun t => Y t w := (cX i w).sub (continuous_const.mul NNReal.continuous_coe)
    have mY t : Measurable (Y t) := ((measurable_pi_apply t).comp (comap_measurable (fun w t => X i t w))).sub_const _
    rw [show E i=(brownianMaxEvent Y 1 b)ᶜ by ext; simp [E,brownianMaxEvent,Y]]
    exact (brownianMaxEvent_measurable cY 1 (fun t _ => mY t) b).compl
  have ind := ((iIndepFun_iff_iIndep _ _ _).mp fam.independent_coordinates).meas_iInter mE
  have prod : P.real (⋂ i, E i) = ∏ i, P.real (E i) := by simp only [Measure.real,ind,ENNReal.toReal_prod]
  have mass : Real.exp (-C*(d:ℝ)^4) ≤ P.real (⋂ i, E i) := by
    rw [prod,show -C*(d:ℝ)^4=(d:ℝ)*(-C*(d:ℝ)^3) by ring,Real.exp_nat_mul]
    apply le_trans (by simp : Real.exp (-C*(d:ℝ)^3)^d ≤ ∏ _i : Fin d, Real.exp (-C*(d:ℝ)^3))
    exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ =>
      tube d hd (fam.coordinate i) (mX i) (cX i) (y i) ((PiLp.norm_apply_le y i).trans hy)
  apply mass.trans (measureReal_mono ?_ (measure_ne_top P _))
  intro w hw t ht
  have ds : 0 < Real.sqrt (d:ℝ) := by positivity
  have coord (i : Fin d) : |B t w i-((t:ℝ) • y) i| ≤ b := by
    simpa only [PiLp.smul_apply,smul_eq_mul,mul_comm (t:ℝ)] using (mem_iInter.mp hw i t ht).le
  rw [← dist_eq_norm]
  apply (dist_le_sqrt_dim_mul_of_coordinates (by dsimp only [b]; positivity) coord).trans_eq
  dsimp only [b]; field_simp

theorem entrance_terminal_tube.{u} {κ M : ℝ} (width : 0 < κ) (reach : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 0 < d → ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      {B : ℝ≥0 → Ω → Space d}, StandardBrownianMotion B P → (∀ w, Continuous (fun t => B t w)) →
      ∀ (T : ℝ≥0), 0 < T → ∀ {σ : ℝ}, σ ∈ Icc 0.1 0.4 →
      ∀ y : Space d, ‖y‖ ≤ M*Real.sqrt T →
        Real.exp (-C*(d:ℝ)^4) ≤ P.real {w | ∀ t ≤ T, ‖σ • B t w-((t:ℝ)/T) • y‖ ≤ κ*Real.sqrt T/d} := by
  obtain ⟨C,hC,tube⟩ := terminal_unit_tube.{u} width (show 0 ≤ 10*M by positivity)
  refine ⟨C,hC,?_⟩
  intro d hd Ω _ P B hB hc T hT σ hσ y hy
  let := hB.gaussian.isProbabilityMeasure
  let r := NNReal.sqrt T
  have root : (r:ℝ) = Real.sqrt (T:ℝ) := Real.coe_sqrt
  have rp : (0:ℝ) < r := by rw [root]; exact Real.sqrt_pos.mpr hT
  have sqr : r^2 = T := NNReal.sq_sqrt T
  have sp : 0 < σ := by linarith only [hσ.1]
  let k := σ*(r:ℝ)
  have kp : 0 < k := mul_pos sp rp
  let V (t : ℝ≥0) (w : Ω) := (r:ℝ)⁻¹ • B (r^2*t) w
  have hV := standardBrownian_diffusion_rescale hB (show 0 < r from rp)
  have cV w : Continuous fun t => V t w :=
    ((hc w).comp (show Continuous (fun t : ℝ≥0 => r^2*t) from continuous_const.mul continuous_id)).const_smul ((r:ℝ)⁻¹)
  have lim : ‖k⁻¹ • y‖ ≤ 10*M := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr kp.le),inv_mul_eq_div,div_le_iff₀ kp]
    change _ ≤ _*(σ*(r:ℝ))
    rw [← root] at hy
    nlinarith only [hy,mul_le_mul_of_nonneg_right hσ.1 (mul_nonneg reach rp.le)]
  apply (tube hd hV cV _ lim).trans (measureReal_mono ?_ (measure_ne_top P _))
  intro w hw t ht
  have u := hw (t/T) ((div_le_one hT).mpr ht)
  have id : k • (V (t/T) w-((t/T:ℝ≥0):ℝ) • k⁻¹ • y) = σ • B t w-((t:ℝ)/T) • y := by
    simp only [V,sqr,mul_div_cancel₀ t hT.ne',NNReal.coe_div,smul_sub,smul_smul]
    congr 2 <;> dsimp [k] <;> field_simp
  rw [← id,norm_smul,Real.norm_of_nonneg kp.le]
  apply (mul_le_mul_of_nonneg_left u kp.le).trans
  rw [← root]
  change σ*(r:ℝ)*(κ/d) ≤ κ*(r:ℝ)/d
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hd)]
  nlinarith only [mul_le_mul_of_nonneg_right (hσ.2.trans (by norm_num : (0.4:ℝ)≤1)) (mul_nonneg width.le rp.le)]

end Capacity.Paper62
