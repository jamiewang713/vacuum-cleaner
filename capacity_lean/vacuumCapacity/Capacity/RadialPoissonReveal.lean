import Capacity.PoissonRevealMartingale
import Capacity.RadialRevealGeometry

/-! The bounded radial-shell stopping construction for the next Poisson point.
The grid and cap are explicit; they will shrink/grow together in the limit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal Topology Classical
namespace Capacity

def radialRevealWindow {d : ℕ} (K : Set (Space d)) (hK : MeasurableSet K)
    (w : Space d) (mesh j : ℕ) : PoissonWindow d :=
  ⟨closedBall w ((j : ℝ) / (mesh + 1)) \ K,
    measurableSet_closedBall.diff hK, isBounded_closedBall.subset sdiff_subset⟩

theorem radialRevealWindow_mono {d : ℕ} (K : Set (Space d)) (hK : MeasurableSet K)
    (w : Space d) (mesh : ℕ) : Monotone (fun j => (radialRevealWindow K hK w mesh j).1) := by
  intro i j hij
  exact sdiff_subset_sdiff_left (closedBall_subset_closedBall
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)))

def firstRadialReveal {d : ℕ} (K : Set (Space d)) (hK : MeasurableSet K)
    (w : Space d) (mesh : ℕ) (q : Configuration d) : ℕ :=
  hittingBtwn (fun j (q : Configuration d) => configurationCount (radialRevealWindow K hK w mesh j) q)
    (Ici 1) 0 ((mesh + 1) ^ 2) q

theorem firstRadialReveal_le {d : ℕ} (K : Set (Space d)) (hK : MeasurableSet K)
    (w : Space d) (mesh : ℕ) (q : Configuration d) :
    firstRadialReveal K hK w mesh q ≤ (mesh + 1) ^ 2 := hittingBtwn_le q

theorem firstRadialReveal_isStoppingTime {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (config : Ω → Configuration d) (hc : Measurable config)
    (K : Set (Space d)) (hK : MeasurableSet K) (w : Space d) (mesh : ℕ) :
    IsStoppingTime (revealFiltration config hc (radialRevealWindow K hK w mesh)
      (radialRevealWindow_mono K hK w mesh))
      (fun ω => (firstRadialReveal K hK w mesh (config ω) : ℕ∞)) := by
  have hadapt : Adapted (revealFiltration config hc (radialRevealWindow K hK w mesh)
      (radialRevealWindow_mono K hK w mesh))
      (fun j ω => configurationCount (radialRevealWindow K hK w mesh j) (config ω)) := by
    intro j
    let E := radialRevealWindow K hK w mesh j
    have hm := (measurable_configurationCount E).comp
      (comap_measurable (fun ω => restrictConfiguration E.1 (config ω)))
    have he (q : Configuration d) : configurationCount E (restrictConfiguration E.1 q) =
        configurationCount E q := by
      rw [configurationCount_restrict E.1 E.2.1]
      congr 1
      exact Subtype.ext (inter_self E.1)
    change Measurable[MeasurableSpace.comap
      (fun ω => restrictConfiguration E.1 (config ω)) inferInstance]
      (fun ω => configurationCount E (config ω))
    simpa only [Function.comp_def, he] using hm
  have hs := hadapt.isStoppingTime_hittingBtwn (s := Ici 1) (n := 0)
    (n' := (mesh + 1) ^ 2) measurableSet_Ici
  exact hs

theorem UnitPoissonCountLaw.firstRadialReveal_lintegral_le_one
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (K : Set (Space d)) (hK : MeasurableSet K)
    (w : Space d) (mesh : ℕ) {M : Set (Space d)} (hM : MeasurableSet M) :
    ∫⁻ ω, ENNReal.ofReal (windowTilt (windowIntersection M hM
      (radialRevealWindow K hK w mesh (firstRadialReveal K hK w mesh (config ω)))) (config ω)) ∂μ ≤ 1 :=
  hProcess.stopped_windowTilt_lintegral_le_one hc _ (radialRevealWindow_mono K hK w mesh) hM
    _ (firstRadialReveal_isStoppingTime config hc K hK w mesh) _
    (fun ω => firstRadialReveal_le K hK w mesh (config ω))

end Capacity
