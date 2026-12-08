import Paper62.ProtectedRadiusValue

/-! The full law of a clipped Poisson query, tested against arbitrary
nonnegative rewards. The two terms retain the terminal radius on a miss
and the spatial location on a discovery. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62

private def queryHitWeight {d : ℕ} (U : Set (Space d)) (c w : Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U)))

private theorem measurable_queryHitWeight {d : ℕ} (hd : 0 < d) {U : Set (Space d)}
    (hU : MeasurableSet U) (c : Space d) : Measurable (queryHitWeight U c) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((continuous_marked_ball_volume_toReal hd c hU).measurable.comp
      (measurable_const.dist measurable_id)).neg))

theorem protected_query_lintegral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) {U : Set (Space d)} (hU : MeasurableSet U) (c : Space d) (L : ℝ≥0)
    (f : QueryOutcome d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (protectedSearch U c L (cfg ω)) ∂μ =
      ENNReal.ofReal (Real.exp (-volume.real (U ∩ closedBall c L))) * f (.inr ()) +
      ∫⁻ w in closedBall c (L:ℝ) ∩ U,
        ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U))) * f (.inl w) := by
  let O (ω : Ω) := protectedSearch U c L (cfg ω)
  let V := ENNReal.ofReal (Real.exp (-volume.real (U ∩ closedBall c L)))
  let m := (volume.restrict (closedBall c (L:ℝ) ∩ U)).withDensity (queryHitWeight U c)
  have mo : Measurable O := measurable_protectedSearch (U := fun _ => U) hc (hU.preimage measurable_snd)
    measurable_const measurable_const
  have hmap : μ.map O = V • Measure.dirac (.inr () : QueryOutcome d) + m.map Sum.inl := by
    ext1 B hB
    let A : Set (Space d) := Sum.inl ⁻¹' B
    let hit := {ω | ∃ w ∈ A, O ω = .inl w}
    let miss := {ω | O ω = .inr ()}
    have ha : MeasurableSet A := hB.preimage measurable_inl
    have mm : MeasurableSet miss := by
      have he : miss = O ⁻¹' range Sum.inr := by ext ω; cases he : O ω <;> simp [miss,he]
      exact he ▸ measurableSet_range_inr.preimage mo
    have hh : μ hit = m A := by
      rw [show m A = ∫⁻ w in A ∩ (closedBall c (L:ℝ) ∩ U), queryHitWeight U c w from by
        dsimp only [m]
        rw [withDensity_apply _ ha,Measure.restrict_restrict ha],← inter_assoc]
      exact protectedSearch_hit_density hp hd hU ha c L
    rw [Measure.map_apply mo hB,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ hB,
      Measure.map_apply measurable_inl hB]
    by_cases hn : (Sum.inr () : QueryOutcome d) ∈ B
    · have he : O ⁻¹' B = hit ∪ miss := by
        ext ω
        cases hv : O ω with
        | inl w => simp [A,hit,miss,hv]
        | inr u => cases u; simp [hit,miss,hv,hn]
      have hj : Disjoint hit miss := Set.disjoint_left.mpr (by
        rintro ω ⟨w,_,hw⟩ hmiss
        have : (Sum.inl w : QueryOutcome d) = Sum.inr () := hw.symm.trans hmiss
        cases this)
      rw [he,measure_union hj mm,hh,indicator_of_mem hn]
      change m A + μ miss = V * 1 + m A
      rw [show μ miss = V from protectedSearch_no_hit hp hU c L,mul_one,add_comm]
    · have he : O ⁻¹' B = hit := by
        ext ω
        cases hv : O ω with
        | inl w => simp [A,hit,hv]
        | inr u => cases u; simp [hit,hv,hn]
      simpa only [he,indicator_of_notMem hn,smul_zero,zero_add] using hh
  change (∫⁻ ω, f (O ω) ∂μ) = _
  rw [← lintegral_map hf mo,hmap,lintegral_add_measure,lintegral_smul_measure,lintegral_dirac' _ hf,
    lintegral_map hf measurable_inl]
  change V * f (.inr ()) + (∫⁻ w, f (.inl w) ∂m) = _
  exact congrArg (V * f (.inr ()) + ·) (lintegral_withDensity_eq_lintegral_mul
    (volume.restrict (closedBall c (L:ℝ) ∩ U)) (measurable_queryHitWeight hd hU c)
    (hf.comp (measurable_inl (α := Space d) (β := Unit))))

/-- Test the local winning-radius measure against any Borel function
of the stopped radius. This integrates the hit payoff only once. -/
theorem winningRadiusMeasure_lintegral {d : ℕ} (hd : 0 < d) {U : Set (Space d)} (hU : MeasurableSet U)
    (c : Space d) {g : Space d → ℝ} (mg : Measurable g) (L : ℝ≥0)
    {f : ℝ → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ r in Ioc 0 (L:ℝ), f r ∂winningRadiusMeasure U c g =
      ∫⁻ w in closedBall c (L:ℝ) ∩ U, ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U)) *
        g w) * f (dist c w) := by
  let ν := winningRadiusMeasure U c g
  let : NullSingletonClass ν := winningRadiusMeasure_null_singletons hd U c g
  have md : Measurable (dist c) := measurable_const.dist measurable_id
  let t (w : Space d) := ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U))*g w)
  have mt : Measurable t := ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp (((continuous_marked_ball_volume_toReal hd c hU).measurable.comp md).neg)).mul mg)
  change (∫⁻ r in Ioc 0 (L:ℝ), f r ∂ν) = _
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := ν)),← lintegral_indicator measurableSet_Icc,
    show ν = ((volume.restrict U).withDensity t).map (dist c) from rfl,
    lintegral_map (mf.indicator measurableSet_Icc) md]
  let v (w : Space d) := (Icc 0 (L:ℝ)).indicator f (dist c w)
  have mv : Measurable v := (mf.indicator measurableSet_Icc).comp md
  change (∫⁻ w, v w ∂(volume.restrict U).withDensity t) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ mt mv,← Measure.restrict_restrict measurableSet_closedBall,
    ← lintegral_indicator measurableSet_closedBall]
  apply lintegral_congr
  intro w
  have he : dist c w ∈ Icc 0 (L:ℝ) ↔ w ∈ closedBall c (L:ℝ) := by simp [mem_closedBall,dist_comm w c,dist_nonneg]
  by_cases hw : w ∈ closedBall c (L:ℝ)
  · simp [Pi.mul_apply,v,he.mpr hw,hw,t]
  · have hn : dist c w ∉ Icc 0 (L:ℝ) := fun h => hw (he.mp h)
    simp only [Pi.mul_apply,v,indicator_of_notMem hn,mul_zero,indicator_of_notMem hw]

end Capacity.Paper62
