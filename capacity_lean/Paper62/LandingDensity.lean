import Paper62.VolumeClock
import Capacity.FirstJumpLawDensity928
import Capacity.PoissonTranslation
import Capacity.Subsection31Jump928

/-! The Lebesgue density of a Poisson landing in the complement of the
previous searches. Filling the old history independently gives an exact
change of measure from the exterior sampler to the full first jump. -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace Capacity.Paper62

private theorem full_firstJump_density {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (x : Space d) :
    μ.map (fun ω => greedyPath (config ω).1 x 1) = volume.withDensity
      (fun z => ENNReal.ofReal (Real.exp (-volume.real (ball x (dist x z))))) := by
  let g (z : Space d) := ENNReal.ofReal (Real.exp (-volume.real (ball x (dist x z))))
  have hm : Measurable g := by
    have hv : Continuous (fun r : ℝ => volume.real (ball x r)) := by
      simpa only [inter_univ, Measure.real] using
        continuous_marked_ball_volume_toReal hd x MeasurableSet.univ
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((hv.measurable.comp (measurable_const.dist measurable_id)).neg))
  have hshift (z : Space d) : g (x + z) =
      ENNReal.ofReal (Real.exp (-(unitBallCoefficient d * ‖z‖ ^ d))) := by
    have hx : dist x (x + z) = ‖z‖ := by simp [dist_eq_norm]
    simp only [g, hx, Measure.real, Draft928.ball_volume_real hd x (norm_nonneg z)]
  ext1 A hA
  have hs : Measurable (x + ·) := measurable_const.add measurable_id
  have ht := hp.greedy_path_event_translation x 0 (hA.preimage (measurable_pi_apply 1))
  simp only [add_zero] at ht
  rw [Measure.map_apply (measurable_greedyPath_eval hc measurable_const 1) hA,
    withDensity_apply _ hA]
  refine ht.trans ?_
  change μ ((fun ω => greedyPath (config ω).1 0 1) ⁻¹' ((x + ·) ⁻¹' A)) = ∫⁻ z in A, g z
  rw [← Measure.map_apply (measurable_greedyPath_eval hc measurable_const 1) (hA.preimage hs)]
  change poissonFirstJumpLaw μ config _ = _
  rw [hp.firstJumpLaw_eq_withDensity928 hd, withDensity_apply _ (hA.preimage hs)]
  have htr := setLIntegral_map (μ := (volume : Measure (Space d))) hA hm hs
  rw [(measurePreserving_add_left volume x).map_eq] at htr
  simpa only [hshift] using htr.symm

private theorem spliced_landing_slice {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (K : Set (Space d)) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (x : Space d) (q : Configuration d) (hi : q.1.Infinite) (A : Set (Space d)) :
    μ {η | greedyPath (spliceConfiguration K q (config η)).1 x 1 ∈ A ∩ Kᶜ} =
      A.indicator (fun z => ENNReal.ofReal (Real.exp (-volume.real (ball x (dist x z) ∩ K))))
        (greedyPath (q.1 \ K) x 1) := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let S := q.1 \ K
  let z := nearestUnvisited S x {x}
  let W : PoissonWindow d := ⟨ball x (dist x z) ∩ K, measurableSet_ball.inter hK,
    isBounded_ball.subset inter_subset_left⟩
  have hS : S.Infinite := q.2.infinite_sdiff_bounded hi hb
  have hl : LocallyFiniteConfiguration S := q.2.mono sdiff_subset
  have hz := nearestUnvisited_spec hl hS x {x}
  have hevent : {η | greedyPath (spliceConfiguration K q (config η)).1 x 1 ∈ A ∩ Kᶜ}
      =ᵐ[μ] {η | z ∈ A ∧ Disjoint (config η).1 W.1} := by
    filter_upwards [hp.disjoint_null_set_ae isClosed_sphere.measurableSet
        (Measure.addHaar_sphere volume x (dist x z)),
      hp.disjoint_null_set_ae (measurableSet_singleton x) (measure_singleton x)] with η hs hx
    let u := spliceConfiguration K q (config η)
    have hsub : S ⊆ u.1 := fun _ hy => Or.inl hy
    let y := nearestUnvisited u.1 x {x}
    have hy := nearestUnvisited_spec u.2 (hS.mono hsub) x {x}
    apply propext
    change y ∈ A ∩ Kᶜ ↔ z ∈ A ∧ Disjoint (config η).1 W.1
    by_cases hv : Disjoint (config η).1 W.1
    · have heq : z = y := by
        apply nearestUnvisited_eq_of_agree_ball hl hS x {x} (R := dist x z) le_rfl
        intro t ht
        refine ⟨fun h => hsub h, ?_⟩
        rintro (h | ⟨htη, htK⟩)
        · exact h
        · rcases ht.lt_or_eq with hlt | he
          · exact False.elim (Set.disjoint_left.mp hv htη ⟨mem_ball.mpr
              (by rwa [dist_comm]), htK⟩)
          · exact False.elim (Set.disjoint_left.mp hs htη (mem_sphere.mpr (by rwa [dist_comm])))
      rw [← heq]
      simp [hv, show z ∉ K from hz.1.1.2]
    · refine ⟨fun h => ?_, fun h => False.elim (hv h.2)⟩
      obtain ⟨t, htη, htW⟩ := Set.not_disjoint_iff.mp hv
      have ht0 : t ≠ x := fun ht => Set.disjoint_left.mp hx htη (by simpa using ht)
      have ht : t ∈ u.1 \ (({x} : Finset (Space d)) : Set (Space d)) :=
        ⟨Or.inr ⟨htη, htW.2⟩, by simpa using ht0⟩
      have hyS : y ∈ S := by
        rcases hy.1.1 with hy | hy
        · exact hy
        · exact False.elim (h.2 hy.2)
      have hmin := hz.2 y ⟨hyS, hy.1.2⟩
      have hlt : dist x t < dist x z := by simpa only [dist_comm t x] using mem_ball.mp htW.1
      exact False.elim (hlt.not_ge (hmin.trans (hy.2 t ht)))
  rw [measure_congr hevent]
  change μ {η | z ∈ A ∧ Disjoint (config η).1 W.1} = A.indicator _ z
  by_cases h : z ∈ A
  · simp only [h, true_and, indicator_of_mem]
    exact hp.void_probability W
  · simp [h]

theorem exterior_landing_density_of_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (x : Space d) {K : Set (Space d)}
    (hK : MeasurableSet K) (hb : Bornology.IsBounded K) :
    μ.map (fun ω => greedyPath ((config ω).1 \ K) x 1) =
      (volume.restrict Kᶜ).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-volume.real (ball x (dist x z) \ K)))) := by
  let : IsProbabilityMeasure μ := hp.isProbabilityMeasure
  let Z (ω : Ω) := greedyPath ((config ω).1 \ K) x 1
  let R (q : Configuration d) := greedyPath q.1 x 1
  let U (p : Ω × Ω) := spliceConfiguration K (config p.1) (config p.2)
  have hZ : Measurable Z := measurable_greedyPath_eval
    ((measurable_restrictConfiguration Kᶜ hK.compl).comp hc) measurable_const 1
  have hR : Measurable R := measurable_greedyPath_eval measurable_id measurable_const 1
  have hU : Measurable U := (measurable_spliceConfiguration hK).comp
    ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd))
  let overlap (z : Space d) := volume.real (ball x (dist x z) ∩ K)
  have hov : Measurable overlap := (continuous_marked_ball_volume_toReal hd x hK).measurable.comp
    (measurable_const.dist measurable_id)
  let weight (z : Space d) := ENNReal.ofReal (Real.exp (-overlap z))
  let undo (z : Space d) := ENNReal.ofReal (Real.exp (overlap z))
  have hw : Measurable weight := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hov.neg)
  have hu : Measurable undo := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hov)
  have hfilled : ((μ.prod μ).map U).map R = (μ.map config).map R :=
    congrArg (fun ν : Measure (Configuration d) => ν.map R)
      (hp.splice_configuration_law_of_measurable hc hK)
  rw [Measure.map_map hR hU, Measure.map_map hR hc] at hfilled
  have htilt : ((μ.map Z).withDensity weight) = (μ.map (R ∘ config)).restrict Kᶜ := by
    ext1 A hA
    rw [Measure.restrict_apply hA, ← hfilled, Measure.map_apply (hR.comp hU) (hA.inter hK.compl),
      Measure.prod_apply ((hA.inter hK.compl).preimage (hR.comp hU)), withDensity_apply _ hA,
      ← lintegral_indicator hA, lintegral_map (hw.indicator hA) hZ]
    apply lintegral_congr_ae
    filter_upwards [hp.ae_infinite hd] with ω hω using
      (spliced_landing_slice hp hd K hK hb x (config ω) hω A).symm
  have cancel : weight * undo = 1 := by
    funext z
    change ENNReal.ofReal (Real.exp (-overlap z)) * ENNReal.ofReal (Real.exp (overlap z)) = 1
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  let whole (z : Space d) := ENNReal.ofReal (Real.exp (-volume.real (ball x (dist x z))))
  have hwhole : Measurable whole := by
    have hv : Continuous (fun r : ℝ => volume.real (ball x r)) := by
      simpa only [inter_univ, Measure.real] using
        continuous_marked_ball_volume_toReal hd x MeasurableSet.univ
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((hv.measurable.comp (measurable_const.dist measurable_id)).neg))
  have hfull : μ.map (R ∘ config) = volume.withDensity whole :=
    full_firstJump_density hp hc hd x
  change μ.map Z = _
  calc
    μ.map Z = ((μ.map Z).withDensity weight).withDensity undo := by
      rw [← withDensity_mul _ hw hu, cancel, withDensity_one]
    _ = (volume.restrict Kᶜ).withDensity (whole * undo) := by
      rw [htilt, hfull, restrict_withDensity hK.compl, withDensity_mul _ hwhole hu]
    _ = _ := by
      congr 1
      funext z
      change ENNReal.ofReal (Real.exp (-volume.real (ball x (dist x z)))) *
        ENNReal.ofReal (Real.exp (overlap z)) = _
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      have h := measureReal_inter_add_sdiff (μ := volume) (s := ball x (dist x z)) hK
        isBounded_ball.measure_lt_top.ne
      dsimp [overlap]
      linarith

/-- The union of the first `n` open search balls, with empty initial history. -/
def openSearchHistory {d : ℕ} (v : Path d) : ℕ → Set (Space d)
  | 0 => ∅
  | n + 1 => openSearchHistory v n ∪ ball (v n) (dist (v n) (v (n+1)))

theorem measurableSet_openSearchHistory {d : ℕ} (n : ℕ) :
    MeasurableSet {p : Path d × Space d | p.2 ∈ openSearchHistory p.1 n} := by
  induction n with
  | zero => simp [openSearchHistory]
  | succ n ih =>
    have tip (i : ℕ) : Measurable (fun p : Path d × Space d => p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    exact ih.union (measurableSet_lt (measurable_snd.dist (tip n)) ((tip n).dist (tip (n+1))))

theorem closedHistory_ae_openSearchHistory {d : ℕ} (hd : 0 < d) (v : Path d) (n : ℕ) :
    closure (pathHistory v n) =ᵐ[volume] openSearchHistory v n := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine (closure_pathHistory_ae_eq hd v n).trans ?_
  induction n with
  | zero =>
    filter_upwards [volume.ae_ne (v 0)] with z hz
    change (z ∈ pathHistory v 0) = (z ∈ openSearchHistory v 0)
    simp [pathHistory, openSearchHistory, hz]
  | succ n ih =>
    filter_upwards [ih, volume.ae_ne (v n), volume.ae_ne (v (n+1))] with z hz h₀ h₁
    change (z ∈ pathHistory v (n+1)) = (z ∈ openSearchHistory v (n+1))
    simp only [pathHistory, openSearchHistory, mem_union, mem_singleton_iff, h₀, h₁, false_or]
    rw [show (z ∈ pathHistory v n) = (z ∈ openSearchHistory v n) from hz]

/-- The conditional Lebesgue density in Section 1, in physical units. -/
def landingDensity {d : ℕ} (n : ℕ) (v : Path d) (z : Space d) : ℝ≥0∞ :=
  (openSearchHistory v n)ᶜ.indicator (fun y =>
    ENNReal.ofReal (Real.exp (-volume.real (ball (v n) (dist (v n) y) \ openSearchHistory v n)))) z

private theorem volume_openSearchHistory {d : ℕ} (hd : 0 < d) (n : ℕ) (v : Path d) (z : Space d) :
    volume.real (ball (v n) (dist (v n) z) \ openSearchHistory v n) = queryVolume n v z := by
  unfold queryVolume freshJumpVolume Measure.real
  congr 1
  apply measure_congr
  filter_upwards [closedHistory_ae_openSearchHistory hd v n] with y hy
  change (y ∈ _ ∧ y ∉ openSearchHistory v n) = (y ∈ _ ∧ y ∉ closure (pathHistory v n))
  rw [show (y ∈ closure (pathHistory v n)) = (y ∈ openSearchHistory v n) from hy]

theorem measurable_landingDensity {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Measurable (fun p : Path d × Space d => landingDensity n p.1 p.2) := by
  simp only [landingDensity, volume_openSearchHistory hd]
  exact ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_queryVolume n).neg)).indicator (measurableSet_openSearchHistory n).compl)

private theorem fixedPrefix_landing_law {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (n : ℕ) (v : Path d) :
    μ.map (fun ω => prefixNextPoint n (v, config ω)) = volume.withDensity (landingDensity n v) := by
  let K := closure (pathHistory v n)
  change μ.map (fun ω => greedyPath ((config ω).1 \ K) (v n) 1) = _
  rw [exterior_landing_density_of_measurable hp hc hd (v n) isClosed_closure.measurableSet
    (pathHistory_bounded v n).closure, ← withDensity_indicator isClosed_closure.measurableSet.compl]
  apply withDensity_congr_ae
  filter_upwards [closedHistory_ae_openSearchHistory hd v n] with z hz
  change (Kᶜ.indicator (fun y => ENNReal.ofReal (Real.exp (-queryVolume n v y))) z) = _
  have hmem : (z ∈ K) = (z ∈ openSearchHistory v n) := hz
  by_cases h : z ∈ K
  · have h' : z ∈ openSearchHistory v n := hmem.mp h
    simp [landingDensity, h, h']
  · have h' : z ∉ openSearchHistory v n := hmem.mpr.mt h
    simp [landingDensity, h, h', volume_openSearchHistory hd]

private theorem next_landing_density_of_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (start : Space d) (n : ℕ)
    {B : Set (Path d × Space d)} (hB : MeasurableSet B) :
    μ {ω | (greedyPrefix start n (config ω), greedyPath (config ω).1 start (n+1)) ∈ B} =
      ∫⁻ v, ∫⁻ z in (fun y => (v, y)) ⁻¹' B, landingDensity n v z
        ∂volume ∂μ.map (fun ω => greedyPrefix start n (config ω)) := by
  let : IsProbabilityMeasure μ := hp.isProbabilityMeasure
  let V (ω : Ω) := greedyPrefix start n (config ω)
  let X (ω : Ω) := greedyPath (config ω).1 start (n+1)
  let Z (p : Ω × Ω) := prefixNextPoint n (V p.1, config p.2)
  have hv : Measurable V := (measurable_greedyPrefix start n).comp hc
  have hx : Measurable X := measurable_greedyPath_eval hc measurable_const _
  have hz : Measurable Z := (measurable_prefixNextPoint n).comp
    ((hv.comp measurable_fst).prodMk (hc.comp measurable_snd))
  have hy : Measurable (fun p : Ω × Ω => (V p.1, Z p)) := (hv.comp measurable_fst).prodMk hz
  have hsec (v : Path d) : MeasurableSet ((fun y => (v, y)) ⁻¹' B) :=
    hB.preimage (measurable_const.prodMk measurable_id)
  have hInner : Measurable (fun v : Path d =>
      ∫⁻ z in (fun y => (v, y)) ⁻¹' B, landingDensity n v z) := by
    simp_rw [← lintegral_indicator (hsec _)]
    exact ((measurable_landingDensity hd n).indicator hB).lintegral_prod_right'
  change μ ((fun ω => (V ω, X ω)) ⁻¹' B) = _
  rw [← Measure.map_apply (hv.prodMk hx) hB, hp.next_point_joint_law_of_measurable hc hd start n]
  change ((μ.prod μ).map (fun p => (V p.1, Z p))) B = _
  rw [Measure.map_apply hy hB, Measure.prod_apply (hB.preimage hy)]
  change _ = ∫⁻ v, _ ∂μ.map V
  rw [lintegral_map hInner hv]
  apply lintegral_congr
  intro ω
  let f (η : Ω) := prefixNextPoint n (V ω, config η)
  have hf : Measurable f := (measurable_prefixNextPoint n).comp (measurable_const.prodMk hc)
  change μ (f ⁻¹' ((fun y => (V ω, y)) ⁻¹' B)) = _
  rw [← Measure.map_apply hf (hsec _), fixedPrefix_landing_law hp hc hd n (V ω),
    withDensity_apply _ (hsec _)]

/-- Conditional next-landing density for the original Poisson count law, tested
against every measurable joint event of the prefix and the next landing. -/
theorem next_landing_density {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (n : ℕ) {B : Set (Path d × Space d)} (hB : MeasurableSet B) :
    μ {ω | (greedyPrefix start n (config ω), greedyPath (config ω).1 start (n+1)) ∈ B} =
      ∫⁻ v, ∫⁻ z in (fun y => (v, y)) ⁻¹' B, landingDensity n v z
        ∂volume ∂μ.map (fun ω => greedyPrefix start n (config ω)) := by
  have h := next_landing_density_of_measurable hp.completion hp.configuration_measurable_completion
    hd start n hB
  have hv : Measurable (fun ω : NullMeasurableSpace Ω μ => greedyPrefix start n (config ω)) :=
    (measurable_greedyPrefix start n).comp hp.configuration_measurable_completion
  have hva : AEMeasurable (fun ω => greedyPrefix start n (config ω)) μ :=
    (measurable_freezePath n).comp_aemeasurable (hp.greedyPath_aemeasurable start)
  have heq : μ.completion.map (fun ω : NullMeasurableSpace Ω μ => greedyPrefix start n (config ω)) =
      μ.map (fun ω => greedyPrefix start n (config ω)) := by
    ext1 P hP
    rw [Measure.map_apply hv hP, Measure.map_apply_of_aemeasurable hva hP]
    rfl
  rw [heq] at h
  exact h

end Capacity.Paper62
