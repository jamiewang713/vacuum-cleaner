import Paper62.SlabDiffusion
import Capacity.BrownianDriftStrip
import Capacity.BrownianRotation

/-! A Brownian tube around one straight segment on the diffusive time
scale of the large monitors. The cost is exponential in d. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical NNReal ENNReal Topology
namespace Capacity.Paper62

private theorem scalar_unit_tube.{u} {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∃ p : ℝ, 0 < p ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ},
      IsBrownianReal X P → (∀ t, Measurable (X t)) → ∀ a : ℝ, |a| ≤ M →
      p ≤ P.real {w | ∀ t : ℝ≥0, t ≤ 1 → |X t w-a*t| < b} := by
  let k : ℝ := b/4
  have kp : 0 < k := by dsimp [k]; positivity
  let q : ℝ≥0 := ⟨k^2,by positivity⟩
  have qp : 0 < q := (show (0:ℝ) < k^2 by positivity)
  let T := q⁻¹
  have tp : 0 < T := inv_pos.mpr qp
  obtain ⟨c,cp,lower⟩ := brownian_drift_strip_entrance_uniform.{u} tp le_rfl (k*M)
  refine ⟨c*(1/2),by positivity,?_⟩
  intro Ω _ P X hX mX a ha
  let := hX.isGaussianProcess.isProbabilityMeasure
  let Y (t : ℝ≥0) (w : Ω) := k⁻¹ * X (q*t) w
  have root : Real.sqrt (q:ℝ) = k := Real.sqrt_sq kp.le
  have hY : IsBrownianReal Y P := by simpa only [root] using hX.smul qp.ne'
  have mY (t) : Measurable (Y t) := (mX (q*t)).const_mul _
  have drift : |k*a| ≤ k*M := by rw [abs_mul,abs_of_pos kp]; gcongr
  apply (lower hY mY drift (show (0:ℝ) < 1/2 by norm_num) (by norm_num) le_rfl le_rfl).trans (measureReal_mono ?_)
  intro w hw t ht
  have tt : t/q ∈ Icc 0 T := ⟨zero_le,by simpa [T,div_eq_mul_inv] using mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr qp.le)⟩
  have bound := hw.1 _ tt
  change (1/2:ℝ)+(k⁻¹*X (q*(t/q)) w-k*a*((t/q:ℝ≥0):ℝ)) ∈ Ioo 0 4 at bound
  rw [mul_div_cancel₀ t qp.ne',NNReal.coe_div] at bound
  have eq : k*(k⁻¹*X t w-k*a*((t:ℝ)/(q:ℝ))) = X t w-a*t := by
    change k*(k⁻¹*X t w-k*a*((t:ℝ)/k^2)) = _
    field_simp
  rw [← eq,abs_mul,abs_of_pos kp]
  have u := abs_lt.mpr (show -4 < k⁻¹*X t w-k*a*((t:ℝ)/(q:ℝ)) ∧ k⁻¹*X t w-k*a*((t:ℝ)/(q:ℝ)) < 4 by
    constructor <;> linarith [bound.1,bound.2])
  exact (mul_lt_mul_of_pos_left u kp).trans_eq (by dsimp [k]; ring)

private theorem diagonal_isometry {d : ℕ} (hd : 0 < d) (y : Space d) :
    ∃ e : Space d ≃ₗᵢ[ℝ] Space d, ∀ i, e y i = ‖y‖/Real.sqrt d := by
  let z : Space d := WithLp.toLp 2 (fun _ => ‖y‖/Real.sqrt d)
  have pos : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have norms : ‖y‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq z]
    change _ = ∑ _i : Fin d, (‖y‖/Real.sqrt d)^2
    simp [div_pow,Real.sq_sqrt pos.le,field]
  let e := (ℝ ∙ (y-z))ᗮ.reflection
  have he : e y = z := Submodule.reflection_sub norms
  exact ⟨e,fun i => by rw [he]⟩

/-- For any fixed tube width and displacement on the scale √d, one
absolute exponential rate works for all positive dimensions, all segment
directions and every standard Brownian law with continuous paths. -/
theorem large_route_unit_tube.{u} {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 0 < d → ∀ {Ω : Type u} [MeasurableSpace Ω]
      {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}, StandardBrownianMotion B P →
      (∀ w, Continuous (fun t => B t w)) → ∀ y : Space d, ‖y‖ ≤ M*Real.sqrt d →
      Real.exp (-C*d) ≤ P.real {w | ∀ t : ℝ≥0, t ≤ 1 → ‖B t w-(t:ℝ) • y‖ ≤ b*Real.sqrt d} := by
  obtain ⟨p,pp,scalar⟩ := scalar_unit_tube.{u} hb M
  let C := 1+|Real.log p|
  have cp : 0 < C := by dsimp [C]; positivity
  refine ⟨C,cp,?_⟩
  intro d hd Ω _ P B hB hc y hy
  let := hB.gaussian.isProbabilityMeasure
  obtain ⟨e,diag⟩ := diagonal_isometry hd y
  have fam := brownian_family_after_isometry hB.gaussian hB.mean hB.covariance hB.continuous_paths e
  let a := ‖y‖/Real.sqrt d
  have ar : |a| ≤ M := by rw [abs_of_nonneg (by dsimp [a]; positivity)]; exact (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))).mpr hy
  let X (i : Fin d) (t : ℝ≥0) (w : Ω) := e (B t w) i
  let E (i : Fin d) := {w | ∀ t : ℝ≥0, t ≤ 1 → |X i t w-a*t| < b}
  have mX (i : Fin d) (t) : Measurable (X i t) :=
    (EuclideanSpace.proj i).continuous.measurable.comp (e.continuous.measurable.comp (hB.measurable t))
  have mE (i : Fin d) : MeasurableSet[MeasurableSpace.comap (fun w t => X i t w) inferInstance] (E i) := by
    let := MeasurableSpace.comap (fun w t => X i t w) inferInstance
    let Y (t : ℝ≥0) (w : Ω) := X i t w-a*t
    have hcY (w) : Continuous fun t => Y t w := ((EuclideanSpace.proj i).continuous.comp (e.continuous.comp (hc w))).sub
      (continuous_const.mul NNReal.continuous_coe)
    have mY (t : ℝ≥0) : Measurable (Y t) :=
      ((measurable_pi_apply t).comp (comap_measurable (fun w t => X i t w))).sub_const _
    have eq : E i = (brownianMaxEvent Y 1 b)ᶜ := by ext w; simp [E,brownianMaxEvent,Y]
    rw [eq]; exact (brownianMaxEvent_measurable hcY 1 (fun t _ => mY t) b).compl
  have indep := ((iIndepFun_iff_iIndep _ _ _).mp fam.independent_coordinates).meas_iInter mE
  have mass : P.real (⋂ i, E i) = ∏ i, P.real (E i) := by simp only [Measure.real,indep,ENNReal.toReal_prod]
  have sub : (⋂ i, E i) ⊆ {w | ∀ t : ℝ≥0, t ≤ 1 → ‖B t w-(t:ℝ) • y‖ ≤ b*Real.sqrt d} := by
    intro w hw t ht
    rw [← e.norm_map (B t w-(t:ℝ) • y),map_sub,map_smul]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ b*Real.sqrt d)).mp
    rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      _ ≤ ∑ _i : Fin d, b^2 := Finset.sum_le_sum fun i _ => by
        have hi := (mem_iInter.mp hw i t ht).le
        change |e (B t w) i-a*t| ≤ b at hi
        change (e (B t w) i-(t:ℝ)*e y i)^2 ≤ b^2
        rw [diag,mul_comm (t:ℝ)]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = _ := by simp; ring
  apply le_trans _ (measureReal_mono (μ := P) sub (measure_ne_top P _))
  rw [mass]
  have price : Real.exp (-C) ≤ p := (Real.le_log_iff_exp_le pp).mp (by dsimp [C]; linarith [neg_abs_le (Real.log p)])
  calc
    _ = ∏ _i : Fin d, Real.exp (-C) := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul,mul_comm]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun i _ => price.trans (scalar (fam.coordinate i) (mX i) a ar))

/-- One physical segment for the large monitors. Its exponential cost
depends only on the relative width and displacement. It applies at every
positive duration T and every diffusion coefficient in the paper's band. -/
theorem large_route_linear_tube.{u} {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 0 < d → ∀ {Ω : Type u} [MeasurableSpace Ω]
      {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}, StandardBrownianMotion B P →
      (∀ w, Continuous (fun t => B t w)) → ∀ (T : ℝ≥0), 0 < T → ∀ {σ : ℝ}, σ ∈ Icc 0.1 0.4 →
      ∀ y : Space d, ‖y‖ ≤ M*Real.sqrt d*Real.sqrt T →
      Real.exp (-C*d) ≤ P.real {w | ∀ t ≤ T, ‖σ • B t w-((t:ℝ)/T) • y‖ ≤ b*Real.sqrt d*Real.sqrt T} := by
  obtain ⟨C,hC,tube⟩ := large_route_unit_tube.{u} hb (10*M)
  refine ⟨C,hC,?_⟩
  intro d hd Ω _ P B hB hc T hT σ hσ y hy
  let := hB.gaussian.isProbabilityMeasure
  let r := NNReal.sqrt T
  have root : (r:ℝ) = Real.sqrt (T:ℝ) := Real.coe_sqrt
  have rp : (0:ℝ) < r := by rw [root]; exact Real.sqrt_pos.mpr hT
  have sqr : r^2 = T := NNReal.sq_sqrt T
  have sp : 0 < σ := by linarith [hσ.1]
  let k := σ*(r:ℝ)
  have kp : 0 < k := mul_pos sp rp
  let V (t : ℝ≥0) (w : Ω) := (r:ℝ)⁻¹ • B (r^2*t) w
  have hV := standardBrownian_diffusion_rescale hB (show 0 < r from rp)
  have cV (w) : Continuous fun t => V t w :=
    ((hc w).comp (show Continuous (fun t : ℝ≥0 => r^2*t) from continuous_const.mul continuous_id)).const_smul (r:ℝ)⁻¹
  have reach : ‖k⁻¹ • y‖ ≤ 10*M*Real.sqrt d := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr kp.le),inv_mul_eq_div,div_le_iff₀ kp]
    change ‖y‖ ≤ _*(σ*(r:ℝ))
    rw [← root] at hy
    nlinarith only [hy,mul_le_mul_of_nonneg_right hσ.1 (show 0 ≤ M*Real.sqrt d*(r:ℝ) by positivity)]
  apply (tube hd hV cV _ reach).trans (measureReal_mono (μ := P) ?_ (measure_ne_top P _))
  intro w hw t ht
  have u := hw (t/T) ((div_le_one (show 0<T from hT)).mpr ht)
  have id : k • (V (t/T) w-((t/T:ℝ≥0):ℝ) • k⁻¹ • y) = σ • B t w-((t:ℝ)/T) • y := by
    simp only [V,sqr,mul_div_cancel₀ t hT.ne',NNReal.coe_div,smul_sub,smul_smul]
    congr 2 <;> dsimp [k] <;> field_simp
  rw [← id,norm_smul,Real.norm_of_nonneg kp.le]
  apply (mul_le_mul_of_nonneg_left u kp.le).trans
  rw [← root]
  change σ*(r:ℝ)*(b*Real.sqrt d) ≤ b*Real.sqrt d*(r:ℝ)
  nlinarith only [mul_le_mul_of_nonneg_right (show σ ≤ 1 by linarith [hσ.2])
    (show 0 ≤ b*Real.sqrt d*(r:ℝ) by positivity)]

end Capacity.Paper62
