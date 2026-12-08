import Paper62.MarkedQueryWeight

/-! The marked count and newly swept volume of a clipped radial query
have normalized exponential mean one for every real tilt. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

universe u

def queryMarkedVolume {d : ℕ} (W : Set (Space d)) (c : Space d) (L : ℝ≥0) (o : QueryOutcome d) : ℝ :=
  volume.real (W ∩ closedBall c (queryRecord c L o).radius)

theorem marked_query_exponential {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) {U : Set (Space d)} (hU : MeasurableSet U) (hb : Bornology.IsBounded U)
    (W : PoissonWindow d) (hw : W.1 ⊆ U) (c : Space d) (L : ℝ≥0) (θ : ℝ) :
    let O (ω : Ω) := protectedSearch U c L (cfg ω)
    ∫⁻ ω, countExponential θ (queryMarkedVolume W.1 c L (O ω)) (queryMarkedCount W.1 (O ω)) ∂μ = 1 := by
  intro O
  let := hp.isProbabilityMeasure
  let ballAt (o : QueryOutcome d) := closedBall c ((queryRecord c L o).radius : ℝ)
  let exterior (o : QueryOutcome d) := windowIntersection (ballAt o)ᶜ measurableSet_closedBall.compl W
  let R (o : QueryOutcome d) (q : Configuration d) := queryExterior U c L o q
  let F (y : QueryOutcome d × Configuration d) :=
    countExponential θ (volume.real W.1) (queryMarkedCount W.1 y.1 + configurationCount W y.2)
  have mF : Measurable F := measurable_countExponential _ measurable_const
    (((measurable_queryMarkedCount W.2.1).comp measurable_fst).add ((measurable_configurationCount W).comp measurable_snd))
  have mO : Measurable O := measurable_protectedSearch (U := fun _ => U) hc (hU.preimage measurable_snd)
    measurable_const measurable_const
  have mR {X : Type u} [MeasurableSpace X] {o : X → QueryOutcome d} (mo : Measurable o)
      {q : X → Configuration d} (mq : Measurable q) : Measurable (fun x => R (o x) (q x)) :=
    measurable_moving_restrictConfiguration mq ((hU.preimage measurable_snd).diff (measurableSet_le
      (measurable_snd.dist measurable_const) (((measurable_queryRadius c L).comp mo).comp measurable_fst)))
  have ml := mO.prodMk (mR mO hc)
  have mr : Measurable (fun v : Ω × Ω => (O v.1,R (O v.1) (cfg v.2))) :=
    (mO.comp measurable_fst).prodMk (mR (mO.comp measurable_fst) (hc.comp measurable_snd))
  have hcount (o : QueryOutcome d) (q : Configuration d) :
      configurationCount W (R o q) = configurationCount (exterior o) q := by
    unfold R queryExterior
    rw [configurationCount_restrict _ (hU.diff measurableSet_closedBall)]
    congr 1
    apply Subtype.ext
    change W.1 ∩ (U \ ballAt o) = W.1 ∩ (ballAt o)ᶜ
    ext z
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hw h.1,h.2⟩⟩
  have hvol (o : QueryOutcome d) : volume.real W.1 =
      queryMarkedVolume W.1 c L o + volume.real (exterior o).1 := by
    have h := measure_inter_add_sdiff W.1 (show MeasurableSet (ballAt o) from measurableSet_closedBall) (μ := volume)
    rw [sdiff_eq_compl_inter,inter_comm (ballAt o)ᶜ W.1] at h
    change (volume W.1).toReal = (volume (W.1 ∩ ballAt o)).toReal + (volume (W.1 ∩ (ballAt o)ᶜ)).toReal
    rw [← h]
    exact ENNReal.toReal_add (poissonWindow_volume_ne_top (windowIntersection (ballAt o) measurableSet_closedBall W))
      (poissonWindow_volume_ne_top (exterior o))
  have fixed (o : QueryOutcome d) :
      ∫⁻ ω, F (o,R o (cfg ω)) ∂μ = countExponential θ (queryMarkedVolume W.1 c L o) (queryMarkedCount W.1 o) := by
    change (∫⁻ ω, countExponential θ (volume.real W.1) (_ + configurationCount W (R o (cfg ω))) ∂μ) = _
    simp only [hcount,hvol o,countExponential_add]
    have mt : Measurable (fun ω => countExponential θ (volume.real (exterior o).1)
        (configurationCount (exterior o) (cfg ω))) :=
      measurable_countExponential θ measurable_const ((measurable_configurationCount (exterior o)).comp hc)
    rw [lintegral_const_mul _ mt,window_countExponential_mean hp,mul_one]
  have eqOnCloud : (fun ω => F (O ω,R (O ω) (cfg ω))) =ᵐ[μ]
      fun ω => countExponential θ (volume.real W.1) (configurationCount W (cfg ω)) := by
    filter_upwards [hp.radial_injective_ae hd c] with ω ht
    unfold F
    rw [hcount,configurationCount_split (ballAt (O ω)) measurableSet_closedBall W (cfg ω),
      count_in_query_ball c L W hw (cfg ω) (ht c (mem_insert ..))]
  have law := congrArg (fun m : Measure (QueryOutcome d × Configuration d) => ∫⁻ y, F y ∂m)
    (protectedSearch_exterior_joint_law hp hc hU hb c L)
  change (∫⁻ y, F y ∂μ.map (fun ω => (O ω,R (O ω) (cfg ω)))) =
    ∫⁻ y, F y ∂(μ.prod μ).map (fun v => (O v.1,R (O v.1) (cfg v.2))) at law
  rw [lintegral_map mF ml,lintegral_map mF mr,lintegral_congr_ae eqOnCloud,window_countExponential_mean hp,
    lintegral_prod (fun v : Ω × Ω => F (O v.1,R (O v.1) (cfg v.2))) (mF.comp mr).aemeasurable] at law
  simpa only [fixed] using law.symm

end Capacity.Paper62
