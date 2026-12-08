import Paper62.EntranceScalarTube
import Paper62.SlabDiffusion
import Capacity.BrownianRotation

/-! Brownian motion in the inward direction and its uniform tube probability. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity.Paper62

theorem entrance_normal_brownian {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) {e : Space d} (unit : ‖e‖=1) :
    IsBrownianReal (fun t w => inner ℝ e (B t w)) P := by
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨R,axis⟩ := exists_isometry_to_axis e i
  have eq (v : Space d) : inner ℝ e v = R v i := by
    rw [← R.inner_map_map,axis,unit,EuclideanSpace.inner_single_left]; simp
  simpa only [eq] using (brownian_family_after_isometry hB.gaussian hB.mean hB.covariance hB.continuous_paths R).coordinate i

theorem entrance_normal_tube.{u} {κ M : ℝ} (width : 0 < κ) (hM : 0 ≤ M) :
    ∃ p : ℝ, 0 < p ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ},
      IsBrownianReal X P → (∀ t, Measurable (X t)) → (∀ w, Continuous (fun t => X t w)) →
      ∀ T : ℝ≥0, 0 < T → ∀ {σ : ℝ}, σ ∈ Icc 0.1 0.4 → ∀ z : ℝ, |z| ≤ M*Real.sqrt T →
      p ≤ P.real {w | ∀ t ≤ T, |σ*X t w-((t:ℝ)/T)*z| < κ*Real.sqrt T} := by
  obtain ⟨C,_,tube⟩ := entrance_scalar_tube.{u} width (show 0 ≤ 10*M by positivity)
  refine ⟨Real.exp (-C),Real.exp_pos _,?_⟩
  intro Ω _ P X hX mX cX T hT σ hσ z hz
  let := hX.isGaussianProcess.isProbabilityMeasure
  let r := Real.sqrt (T:ℝ)
  have rp : 0 < r := Real.sqrt_pos.mpr hT
  have sp : 0 < σ := by linarith only [hσ.1]
  have kp : 0 < σ*r := mul_pos sp rp
  let V (t : ℝ≥0) (w : Ω) := r⁻¹*X (T*t) w
  have hV : IsBrownianReal V P := hX.smul hT.ne'
  have mV t : Measurable (V t) := (mX (T*t)).const_mul _
  have cV w : Continuous fun t => V t w := continuous_const.mul ((cX w).comp (continuous_const.mul continuous_id))
  let v := z/(σ*r)
  have lim : |v| ≤ 10*M := by
    rw [abs_div,abs_of_pos kp,div_le_iff₀ kp]
    change |z| ≤ M*r at hz
    nlinarith only [hz,mul_le_mul_of_nonneg_right hσ.1 (mul_nonneg hM rp.le)]
  have h := tube 1 (by decide) hV mV cV v lim
  simp only [Nat.cast_one,one_pow,mul_one,Real.sqrt_one,div_one] at h
  apply h.trans (measureReal_mono ?_ (measure_ne_top P _))
  intro w hw t ht
  have val := hw (t/T) ((div_le_one hT).mpr ht)
  change |r⁻¹*X (T*(t/T)) w-v*((t/T:ℝ≥0):ℝ)| < κ at val
  rw [mul_div_cancel₀ _ hT.ne',NNReal.coe_div] at val
  have eq : σ*X t w-((t:ℝ)/T)*z = σ*r*(r⁻¹*X t w-v*((t:ℝ)/T)) := by
    dsimp only [v]; field_simp
  rw [eq,abs_mul,abs_of_pos kp]
  apply (mul_lt_mul_of_pos_left val kp).trans_le
  change _ ≤ κ*r
  nlinarith only [mul_le_mul_of_nonneg_right (hσ.2.trans (by norm_num : (0.4:ℝ) ≤ 1)) (mul_nonneg rp.le width.le)]

end Capacity.Paper62
