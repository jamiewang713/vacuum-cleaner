import Capacity.PoissonFirstPointMarked

/-! The marked first-search inequality with an arbitrary search center.
Unlike a greedy restart, the center need not belong to the erased history;
this is the version needed for exterior demon searches. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal Topology Classical
namespace Capacity

theorem UnitPoissonCountLaw.first_search_marked_exponential_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d)
    (K : Set (Space d)) (hK : MeasurableSet K) (hKb : Bornology.IsBounded K)
    (w : Space d) {M : Set (Space d)} (hM : MeasurableSet M) :
    ∫⁻ ω, ENNReal.ofReal (firstPointMarkedTilt K M w
      (nearestUnvisited ((config ω).1 \ K) w ∅)) ∂μ ≤ 1 := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let F : ℕ → Ω → ℝ≥0∞ := fun mesh ω => ENNReal.ofReal
    (windowTilt (windowIntersection M hM (radialRevealWindow K hK w mesh
      (firstRadialReveal K hK w mesh (config ω)))) (config ω))
  have hF (mesh : ℕ) : AEMeasurable (F mesh) μ := by
    have hm := hProcess.windowTilt_martingale hc (radialRevealWindow K hK w mesh)
      (radialRevealWindow_mono K hK w mesh) hM
    have hs := firstRadialReveal_isStoppingTime config hc K hK w mesh
    have hb (ω : Ω) : (firstRadialReveal K hK w mesh (config ω) : ℕ∞) ≤ (mesh + 1) ^ 2 := by
      exact_mod_cast firstRadialReveal_le K hK w mesh (config ω)
    have hi := hm.submartingale.integrable_stoppedValue hs hb
    exact ENNReal.measurable_ofReal.comp_aemeasurable hi.aestronglyMeasurable.aemeasurable
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun mesh => F mesh ω) atTop
      (𝓝 (ENNReal.ofReal (firstPointMarkedTilt K M w
        (nearestUnvisited ((config ω).1 \ K) w ∅)))) := by
    filter_upwards [hProcess.ae_infinite hd, hProcess.radial_injective_ae hd w] with ω hi ht
    let q := config ω
    have hlocal : LocallyFiniteConfiguration (q.1 \ K) :=
      fun u r => (q.2 u r).subset (fun _ hx => ⟨hx.1.1, hx.2⟩)
    have hinfinite := q.2.infinite_sdiff_bounded hi hKb
    have hs := nearestUnvisited_spec hlocal hinfinite w ∅
    simp only [Finset.coe_empty, sdiff_empty] at hs
    exact ENNReal.tendsto_ofReal (firstRadialReveal_tilt_tendsto hd K hK w q hs.1 hs.2
      (ht w (Or.inl rfl)) hM)
  calc
    _ = ∫⁻ ω, liminf (fun mesh => F mesh ω) atTop ∂μ :=
      lintegral_congr_ae (hlim.mono (fun _ h => h.liminf_eq.symm))
    _ ≤ liminf (fun mesh => ∫⁻ ω, F mesh ω ∂μ) atTop := lintegral_liminf_le' hF
    _ ≤ 1 := liminf_le_of_frequently_le' (Frequently.of_forall (fun mesh =>
      hProcess.firstRadialReveal_lintegral_le_one hc K hK w mesh hM))

end Capacity
