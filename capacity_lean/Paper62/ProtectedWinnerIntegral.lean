import Paper62.ProtectedTerminalValue

/-! The winning-region contribution on page 9, expressed in the
local winning-radius measure on the real line. Both the winner's
location and the radius observed by all losing regions may be tested. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

private theorem integral_accepted_radius {d : ℕ} (hd : 0 < d) {U A : Set (Space d)}
    (hU : MeasurableSet U) (hA : MeasurableSet A) (c : Space d) {J : Set ℝ}
    (hJ : MeasurableSet J) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r in J, f r ∂winningRadiusMeasure U c (A.indicator (fun _ => 1)) =
      ∫⁻ w in (((dist c) ⁻¹' J) ∩ A) ∩ U,
        ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U))) * f (dist c w) := by
  let t (w : Space d) := Real.exp (-volume.real (ball c (dist c w) ∩ U))
  have md : Measurable (dist c) := measurable_const.dist measurable_id
  have mt : Measurable t := Real.measurable_exp.comp
    (((continuous_marked_ball_volume_toReal hd c hU).measurable.comp md).neg)
  let density (w : Space d) := ENNReal.ofReal (t w * A.indicator (fun _ => (1:ℝ)) w)
  let test (w : Space d) := J.indicator f (dist c w)
  have mw : Measurable density := ENNReal.measurable_ofReal.comp (mt.mul ((measurable_const (a := (1:ℝ))).indicator hA))
  have mh : Measurable test := (hf.indicator hJ).comp md
  rw [← lintegral_indicator hJ,winningRadiusMeasure,lintegral_map (hf.indicator hJ) md]
  change (∫⁻ w, test w ∂(volume.restrict U).withDensity density) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ mw mh]
  let B := ((dist c) ⁻¹' J) ∩ A
  have hB : MeasurableSet B := (hJ.preimage md).inter hA
  rw [← Measure.restrict_restrict hB,← lintegral_indicator hB]
  apply lintegral_congr
  intro w
  by_cases ha : w ∈ A <;> by_cases hj : dist c w ∈ J <;>
    simp [Pi.mul_apply,ha,hj,B,t,density,test]

/-- If i wins with a point in A and the other regions' recorded
radius lies in T, its probability is the product of the other void
factors integrated against i's accepted-discovery measure. -/
theorem protected_race_radius_integral {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    (I : Finset ι) (U : ι → Set (Space d)) (hU : ∀ i, MeasurableSet (U i))
    (hdj : (I : Set ι).PairwiseDisjoint U) (c : Space d) (L : ℝ≥0) {i : ι} (hi : i ∈ I)
    {A : Set (Space d)} (hA : MeasurableSet A) {T : Set ℝ} (hT : MeasurableSet T) :
    μ {ω | ∃ w ∈ ((dist c) ⁻¹' T ∩ A) ∩ U i,
      protectedSearch (⋃ j ∈ I, U j) c L (cfg ω) = Sum.inl w} =
      ∫⁻ r in Ioc 0 (L:ℝ) ∩ T, ∏ j ∈ I.erase i,
        ENNReal.ofReal (Real.exp (-volume.real (ball c r ∩ U j)))
        ∂winningRadiusMeasure (U i) c (A.indicator (fun _ => 1)) := by
  let ν := winningRadiusMeasure (U i) c (A.indicator (fun _ => 1))
  let : NullSingletonClass ν := winningRadiusMeasure_null_singletons hd _ _ _
  have md : Measurable (dist c) := measurable_const.dist measurable_id
  let v (j : ι) (r : ℝ) := ENNReal.ofReal (Real.exp (-volume.real (ball c r ∩ U j)))
  have mv (j : ι) : Measurable (v j) := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (continuous_marked_ball_volume_toReal hd c (hU j)).measurable.neg)
  have mf : Measurable (fun r => ∏ j ∈ I.erase i, v j r) := Finset.measurable_fun_prod _ fun j _ => mv j
  have he : (Ioc 0 (L:ℝ) ∩ T : Set ℝ) =ᵐ[ν] (Icc 0 (L:ℝ) ∩ T : Set ℝ) :=
    (Ioc_ae_eq_Icc (μ := ν)).inter (Filter.EventuallyEq.rfl)
  change _ = ∫⁻ r in Ioc 0 (L:ℝ) ∩ T, (∏ j ∈ I.erase i, v j r) ∂ν
  rw [Measure.restrict_congr_set he,integral_accepted_radius hd (hU i) hA c (measurableSet_Icc.inter hT) mf,
    protected_race_winner_density hp hd I U (fun j _ => hU j) hdj c L hi ((hT.preimage md).inter hA)]
  have hs : ((((dist c) ⁻¹' T) ∩ A) ∩ U i) ∩ closedBall c (L:ℝ) =
      (((dist c) ⁻¹' (Icc 0 (L:ℝ) ∩ T)) ∩ A) ∩ U i := by
    ext w
    simp only [mem_inter_iff,mem_preimage,mem_Icc,mem_closedBall,dist_comm w c,dist_nonneg,true_and]
    tauto
  rw [hs]
  exact lintegral_congr fun w => (I.mul_prod_erase (fun j => v j (dist c w)) hi).symm

end Capacity.Paper62
