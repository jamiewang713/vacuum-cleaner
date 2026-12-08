import Paper62.RouteFluctuations
import Capacity.BrownianHeldStrip
import Capacity.BrownianRotation

/-! The dimension-independent inward route for the small monitors, page 14. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal Topology RealInnerProductSpace
namespace Capacity.Paper62

private theorem scalar_inward_hold.{u} :
    ∃ g : ℝ, 0 < g ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ},
      IsBrownianReal X P → (∀ t, Measurable (X t)) → ∀ a : ℝ, 0 < a →
      g ≤ P.real {w | ∀ t : ℝ≥0, a^2 ≤ (t:ℝ) → (t:ℝ) ≤ 8*a^2 → X t w ≤ -60000*a} := by
  let lo : ℝ≥0 := 1/40000^2
  let hi : ℝ≥0 := 8/40000^2
  obtain ⟨g,hg,held⟩ := brownian_held_strip_uniform.{u} (lo := lo) (hi := hi)
    (by norm_num [lo]) (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (b := 1/2) (by norm_num)
  refine ⟨g,hg,?_⟩
  intro Ω _ P X hX mX a ha
  let := hX.isGaussianProcess.isProbabilityMeasure
  let q : ℝ≥0 := ⟨(40000*a)^2,by positivity⟩
  have hq : 0 < q := by change (0:ℝ) < (40000*a)^2; positivity
  let Y (t : ℝ≥0) (w : Ω) := (40000*a)⁻¹ * (-X (q*t) w)
  have sq : Real.sqrt (q:ℝ) = 40000*a := Real.sqrt_sq (by positivity)
  have hY : IsBrownianReal Y P := by simpa only [sq,Pi.neg_apply] using hX.neg.smul hq.ne'
  have mY (t) : Measurable (Y t) := (mX (q*t)).neg.const_mul _
  apply (held hY mY le_rfl (by norm_num)).trans (measureReal_mono ?_)
  intro w hw t start finish
  have ts : t/q ∈ Icc lo hi := by
    constructor
    · apply (le_div_iff₀ hq).mpr
      change ((1:ℝ)/40000^2)*(40000*a)^2 ≤ (t:ℝ)
      linarith
    · apply (div_le_iff₀ hq).mpr
      change (t:ℝ) ≤ ((8:ℝ)/40000^2)*(40000*a)^2
      linarith
  have inward := (hw.2 _ ts).1
  change 2 < 1/2+(40000*a)⁻¹*(-X (q*(t/q)) w) at inward
  rw [mul_div_cancel₀ t hq.ne'] at inward
  have mult := mul_lt_mul_of_pos_left inward (show 0 < 40000*a by positivity)
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ (by positivity : (40000*a:ℝ) ≠ 0),one_mul] at mult
  linarith

private theorem small_route_geometry {d : ℕ} (hd : 65536 ≤ d) {R a : ℝ} (ha : 0 < a)
    (unit : a*d = R) (x y : Space d) (start : ‖x‖ ≤ R+5*a) (small : ‖y‖ ≤ 64*a*Real.sqrt d) :
    ‖x+y‖ < 2*R ∧ (inner ℝ x y ≤ ‖x‖*(-6000*a) → ‖x+y‖ ≤ R-2*a) := by
  have dr : (65536:ℝ) ≤ d := by exact_mod_cast hd
  have root : (256:ℝ) ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have dR : 65536*a ≤ R := by nlinarith only [unit,mul_le_mul_of_nonneg_left dr ha.le]
  have bR : 64*a*Real.sqrt d ≤ R/4 := by
    have lowerSq := mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg (d:ℝ))
    rw [← sq,Real.sq_sqrt (Nat.cast_nonneg d)] at lowerSq
    nlinarith only [unit,mul_le_mul_of_nonneg_left lowerSq ha.le]
  have sum := norm_add_le x y
  refine ⟨by linarith,?_⟩
  intro axis
  by_cases deep : ‖x‖ ≤ R/2
  · linarith
  have sy := pow_le_pow_left₀ (norm_nonneg _) small 2
  have sx := pow_le_pow_left₀ (norm_nonneg _) start 2
  have normSq : (64*a*Real.sqrt d)^2 = 4096*a*R := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d),← unit]; ring
  rw [normSq] at sy
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ R-2*a)).mp
  rw [norm_add_sq_real]
  nlinarith only [sx,sy,axis,mul_lt_mul_of_pos_right (lt_of_not_ge deep) ha,
    mul_le_mul_of_nonneg_right dR ha.le,sq_nonneg a]

/-- A fixed positive probability confines the physical Brownian test to
the outer ball and holds it two units of R/d inside the spending ball
through the whole terminal time interval. -/
theorem small_inward_route.{u} :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      {B : ℝ≥0 → Ω → Space d}, StandardBrownianMotion B P → (∀ w, Continuous (fun t => B t w)) →
      ∀ (x : Space d) {R σ : ℝ}, 0 < R → σ ∈ Icc 0.1 0.4 → ‖x‖ ≤ R+5*(R/d) →
      let a := R/d
      g ≤ P.real {w | (∀ t : ℝ≥0, (t:ℝ) ≤ 8*a^2 → ‖x+σ • B t w‖ < 2*R) ∧
        ∀ t : ℝ≥0, a^2 ≤ (t:ℝ) → (t:ℝ) ≤ 8*a^2 → ‖x+σ • B t w‖ ≤ R-2*a} := by
  obtain ⟨p,hp,axis⟩ := scalar_inward_hold.{u}
  have vanish : Tendsto (fun d : ℕ => Real.exp (-(d:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  refine ⟨p/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 65536,vanish.eventually (gt_mem_nhds (by positivity : 0<p/2))] with d hd err
  intro Ω _ P B hB hc x R σ hR hσ start a
  let := hB.gaussian.isProbabilityMeasure
  have dp : 0 < d := by omega
  have dr : (0:ℝ) < d := Nat.cast_pos.mpr dp
  have ha : 0 < a := div_pos hR dr
  have unit : a*d = R := div_mul_cancel₀ _ dr.ne'
  let i : Fin d := ⟨0,dp⟩
  obtain ⟨e,hx⟩ := exists_isometry_to_axis x i
  let X (t : ℝ≥0) (w : Ω) := e (B t w) i
  have fam := brownian_family_after_isometry hB.gaussian hB.mean hB.covariance hB.continuous_paths e
  have mX (t) : Measurable (X t) := (EuclideanSpace.proj i).continuous.measurable.comp (e.continuous.measurable.comp (hB.measurable t))
  have hold := axis (fam.coordinate i) mX a ha
  let T : ℝ≥0 := ⟨8*a^2,by positivity⟩
  let b := 64*a*Real.sqrt d
  have root : 0 < Real.sqrt d := Real.sqrt_pos.mpr dr
  have bpos : 0 < b := by dsimp [b]; positivity
  let A := {w | ∀ t : ℝ≥0, a^2 ≤ (t:ℝ) → (t:ℝ) ≤ 8*a^2 → X t w ≤ -60000*a}
  let bad := {w | ∃ t ≤ T, b < ‖σ • B t w‖}
  have tail : P bad ≤ ENNReal.ofReal (Real.exp (-(d:ℝ))) := by
    apply route_scaled_maximum_bound dp hB hc (T := T) (show 0<T from (show (0:ℝ)<8*a^2 by positivity)) bpos dr.le
      ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
    change 32*(8*a^2)*((d:ℝ)+4*d) ≤ (64*a*Real.sqrt d)^2
    rw [mul_pow,Real.sq_sqrt dr.le]; nlinarith [mul_nonneg (sq_nonneg a) dr.le]
  have sub : A \ bad ⊆ {w | (∀ t : ℝ≥0, (t:ℝ) ≤ 8*a^2 → ‖x+σ • B t w‖ < 2*R) ∧
      ∀ t : ℝ≥0, a^2 ≤ (t:ℝ) → (t:ℝ) ≤ 8*a^2 → ‖x+σ • B t w‖ ≤ R-2*a} := by
    rintro w ⟨held,good⟩
    have geom (t : ℝ≥0) (ht : (t:ℝ) ≤ 8*a^2) := small_route_geometry hd ha unit x (σ • B t w) start
      (le_of_not_gt fun h => good ⟨t,ht,h⟩)
    refine ⟨fun t ht => (geom t ht).1,?_⟩
    intro t hlo hhi
    apply (geom t hhi).2
    have ip : inner ℝ x (σ • B t w) = ‖x‖*(σ*X t w) := by
      rw [← e.inner_map_map,hx,map_smul,EuclideanSpace.inner_single_left]
      simp [X]
    rw [ip]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_left (held t hlo hhi) (show 0 ≤ σ by linarith [hσ.1])
    nlinarith [mul_le_mul_of_nonneg_right hσ.1 ha.le]
  have hb : P.real bad ≤ Real.exp (-(d:ℝ)) := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le tail
  have union := le_measureReal_sdiff (μ := P) (s₁ := A) (s₂ := bad) (measure_ne_top P bad)
  apply le_trans _ (measureReal_mono (μ := P) sub)
  change p ≤ P.real A at hold
  change Real.exp (-(d:ℝ)) < p/2 at err
  linarith

end Capacity.Paper62
