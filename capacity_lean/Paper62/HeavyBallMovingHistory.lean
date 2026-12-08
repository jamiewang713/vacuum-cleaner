import Paper62.HeavyBallHistoryScale
import Paper62.EntranceTerminalBudget
import Mathlib.Analysis.PSeries

/-! Summing the moving-buffer estimate against H1 along the original Poisson walk. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical
namespace Capacity.Paper62

/-- The pointwise estimate on page 23 with the exponents of the angular and radial
terms. H1 is used only at the indicated lag. -/
theorem heavy_ball_moving_history_at {C : ℝ} (cp : 0<C) :
    ∃ L : ℝ, 0<L ∧ ∀ {d j : ℕ}, 7≤d → 1≤j → ∀ {s γ ξ : ℝ}, 1≤s →
      0≤γ → γ≤1 → 0≤ξ → ξ≤1/2 → ⌊(1/4096)*s^2/d⌋₊<j →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (v : Space d) (F : Set (Space d)),
      (∀ u : ℝ, 1≤u → ∃ S : Finset (Space d), F ∩ ball v u ⊆ ⋃ z ∈ S, ball z 1 ∧
        (S.card:ℝ)≤(5000000*Real.sqrt d)^(8*d)*(max s (u+2))^6) →
      poissonGreedyLaw μ cfg 0 {V | ‖V j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹) →
      poissonGreedyLaw μ cfg v {V | V j ∈ cthickening (C*(s^γ+(j:ℝ)^ξ)) F} ≤
        ENNReal.ofReal (((j:ℝ)^10)⁻¹+Real.exp (L*d*Real.log (2*d))*
          (j:ℝ)^(3-((d:ℝ)-1)*(1/4-max (γ/2) ξ))) := by
  obtain ⟨L,Lp,cost⟩ := heavy_ball_moving_buffer_scale cp
  refine ⟨L,Lp,?_⟩
  intro d j hd hj s γ ξ s1 gp g1 ep e1 cutoff Ω _ μ cfg hp v F cover ret
  let b := (j:ℝ)^(1/4:ℝ)
  let w := C*(s^γ+(j:ℝ)^ξ)
  let ν := transitionLaw (poissonGreedyLaw μ cfg) j v
  have sp := zero_lt_one.trans_le s1
  have b1 : 1≤b := Real.one_le_rpow (by exact_mod_cast hj) (by norm_num)
  have near : ν (ball v b) ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹) := by
    have m : MeasurableSet ((fun z : Space d => v+z) ⁻¹' ball v b) :=
      measurableSet_ball.preimage (measurable_const.add measurable_id)
    dsimp only [ν]
    rw [hp.poissonGreedyLaw_eq_translatedFreshLaw,translated_transition_apply _ _ _ measurableSet_ball,
      Measure.map_apply (measurable_pi_apply j) m]
    apply (measure_mono ?_).trans ret
    intro Y h
    have radius : dist (v+Y j) v < b := h
    change ‖Y j‖≤b
    simpa only [dist_eq_norm,add_sub_cancel_left] using radius.le
  have far := moving_history_far_endpoint hd hp F v hj (by positivity) s1
    (show 0≤w by dsimp [w]; positivity) b1 cover
  have inc : cthickening w F ⊆ ball v b ∪ (cthickening w F \ ball v b) := by
    intro y hy
    by_cases h : y ∈ ball v b
    · exact Or.inl h
    · exact Or.inr ⟨hy,h⟩
  have bound := (measure_mono (μ:=ν) inc).trans ((measure_union_le ..).trans (add_le_add near
    (far.trans (ENNReal.ofReal_le_ofReal (cost hd hj s1 gp g1 ep e1 cutoff)))))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at bound
  change poissonGreedyLaw μ cfg v ((fun W : Path d => W j) ⁻¹' cthickening w F) ≤ _
  rwa [← transitionLaw_apply _ _ _ isClosed_cthickening.measurableSet]

/-- The entire moving-history loss is less than any prescribed dimension-exponential
route cost on the induction radius band. The time horizon may be any finite horizon
through which the return bounds are available. -/
theorem heavy_ball_moving_history {α C : ℝ} (hpα : 0<α) (cp : 0<C) (K B : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {s γ ξ : ℝ}, 0<s → (d:ℝ)^(-K)*Real.exp (α*d)≤Real.log s →
      0≤γ → γ≤1/5 → 0≤ξ → ξ≤1/10 → ∀ H : ℕ,
      let T := ⌊(1/4096)*s^2/d⌋₊
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (v : Space d) (F : Set (Space d)),
      (∀ u : ℝ, 1≤u → ∃ S : Finset (Space d), F ∩ ball v u ⊆ ⋃ z ∈ S, ball z 1 ∧
        (S.card:ℝ)≤(5000000*Real.sqrt d)^(8*d)*(max s (u+2))^6) →
      (∀ j ∈ Finset.Ioc T H, poissonGreedyLaw μ cfg 0 {V | ‖V j‖≤(j:ℝ)^(1/4:ℝ)} ≤
        ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      poissonGreedyLaw μ cfg v {V | ∃ j ∈ Finset.Ioc T H, V j ∈ cthickening (C*(s^γ+(j:ℝ)^ξ)) F} ≤
        ENNReal.ofReal (Real.exp (-B*d)) := by
  obtain ⟨L,Lp,lag⟩ := heavy_ball_moving_history_at cp
  let Z := ∑' j : ℕ, ((j:ℝ)^2)⁻¹
  filter_upwards [entrance_log_scale hpα K 3,eventually_ge_atTop 4096,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (2*L) (max (B+1) (2*Z)))]
    with d base hd scale
  have d4 : (4096:ℝ)≤d := by exact_mod_cast hd
  have dp : 0<(d:ℝ) := by linarith only [d4]
  have d1 : (1:ℝ)≤d := by linarith only [d4]
  have ldim := (le_max_left ..).trans scale
  have bdim := (le_max_left ..).trans ((le_max_right ..).trans scale)
  have zdim := (le_max_right ..).trans ((le_max_right ..).trans scale)
  intro s γ ξ sp range gp g1 ep e1 H T Ω _ μ cfg hp v F cover ret
  have long := base.trans range
  have sdim : 4096*(d:ℝ)≤s := by
    nlinarith only [long,Real.log_le_sub_one_of_pos sp,
      mul_le_mul_of_nonneg_right d4 dp.le,le_self_pow₀ d1 (by decide : 2≠0),
      mul_le_mul_of_nonneg_right d1 (sq_nonneg (d:ℝ))]
  have s1 : 1≤s := by linarith only [sdim,d1]
  have small : max (γ/2) ξ ≤ 1/10 := max_le (by linarith only [g1]) e1
  let J := Finset.Ioc T H
  let E (j : ℕ) := {V : Path d | V j ∈ cthickening (C*(s^γ+(j:ℝ)^ξ)) F}
  have weight (j : ℕ) (hj : j ∈ J) :
      poissonGreedyLaw μ cfg v (E j) ≤ ENNReal.ofReal (2*Real.exp (-(B+1)*d)*((j:ℝ)^2)⁻¹) := by
    have late := (Finset.mem_Ioc.mp hj).1
    have jp : 1≤j := by omega
    have jr : (0:ℝ)<j := Nat.cast_pos.mpr jp
    have sj : s≤(j:ℝ) := by
      have num := (Nat.floor_lt (by positivity : 0≤(1/4096)*s^2/d)).mp late
      apply le_trans _ num.le
      apply (le_div_iff₀ dp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right sdim sp.le]
    have logj := long.trans (Real.log_le_log sp sj)
    have coeff : L*d*Real.log (2*d) ≤ Real.log j := by
      nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : 0<2*(d:ℝ)))
        (mul_pos Lp dp).le,mul_le_mul_of_nonneg_right ldim (sq_nonneg (d:ℝ)),logj,Lp,dp,mul_pos Lp dp]
    have powBound : 3-((d:ℝ)-1)*(1/4-max (γ/2) ξ) ≤ -11 := by
      nlinarith only [d4,mul_le_mul_of_nonneg_left small (sub_nonneg.mpr d1)]
    have angle : Real.exp (L*d*Real.log (2*d))*(j:ℝ)^(3-((d:ℝ)-1)*(1/4-max (γ/2) ξ)) ≤ ((j:ℝ)^10)⁻¹ := by
      have left := (Real.le_log_iff_exp_le jr).mp coeff
      have n1 : (1:ℝ)≤j := by exact_mod_cast jp
      have right := Real.rpow_le_rpow_of_exponent_le n1 powBound
      apply (mul_le_mul left right (by positivity) jr.le).trans_eq
      rw [Real.rpow_neg jr.le,show (11:ℝ)=(11:ℕ) by norm_num,Real.rpow_natCast,pow_succ]; field_simp
    have pay : ((j:ℝ)^10)⁻¹ ≤ Real.exp (-(B+1)*d)*((j:ℝ)^2)⁻¹ := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_inv,Real.log_pow,Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp,Real.log_inv,Real.log_pow]; push_cast
      nlinarith only [logj,mul_le_mul_of_nonneg_right bdim dp.le,
        mul_le_mul_of_nonneg_right d1 (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
    apply (lag (by omega) jp s1 gp (by linarith only [g1]) ep (by linarith only [e1]) late hp v F cover (ret j hj)).trans
    apply ENNReal.ofReal_le_ofReal
    linarith only [angle,pay]
  have sub : {V : Path d | ∃ j ∈ J, V j ∈ cthickening (C*(s^γ+(j:ℝ)^ξ)) F} ⊆ ⋃ j ∈ J, E j :=
    fun _ ⟨j,hj,h⟩ => mem_iUnion₂.mpr ⟨j,hj,h⟩
  apply ((measure_mono sub).trans ((measure_biUnion_finset_le ..).trans (Finset.sum_le_sum weight))).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have sum := (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2)).sum_le_tsum J (fun _ _ => by positivity)
  apply (mul_le_mul_of_nonneg_left sum (by positivity)).trans
  have pay : 2*Z≤Real.exp (d:ℝ) := by linarith only [zdim,Real.add_one_le_exp (d:ℝ)]
  calc
    _ = Real.exp (-(B+1)*d)*(2*Z) := by dsimp only [Z]; ring
    _ ≤ Real.exp (-(B+1)*d)*Real.exp d := mul_le_mul_of_nonneg_left pay (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Capacity.Paper62
