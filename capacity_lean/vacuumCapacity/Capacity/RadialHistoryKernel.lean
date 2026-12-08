import Capacity.IsotropicBallMass
import Capacity.ThickeningKernel

/-! The radial H1 stated in main.tex and a history kernel obtained from it.
The far term uses the cleaner's proved rotational symmetry, not the stronger
spatial H1. Its integral still needs a quantitative volume-growth estimate. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

/-- The manuscript's origin-based radial escape input, with its inclusive
time horizon and exponent 10. No spatial transition estimate is included. -/
def RadialH1 {d : ℕ} (law : Parameters.FreshLaw d) (T : ℝ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ T →
    law 0 {w | ‖w t‖ ≤ (t : ℝ) ^ (1 / 4 : ℝ)} ≤ ENNReal.ofReal ((t : ℝ) ^ (-10 : ℝ))

def angularBallBound (d : ℕ) (r : ℝ) (z : Space d) : ℝ≥0∞ :=
  volume (ball (0 : Space d) (2 * r)) / volume (radialBand (d := d) ‖z‖ r)

theorem measurable_angularBallBound (d : ℕ) (r : ℝ) : Measurable (angularBallBound d r) := by
  have hm : Measurable (fun z : Space d => volume (radialBand (d := d) ‖z‖ r)) :=
    measurable_measure_prodMk_left (show MeasurableSet
      {p : Space d × Space d | |‖p.2‖ - ‖p.1‖| < r} from
        measurableSet_lt (by fun_prop) measurable_const)
  exact measurable_const.div hm

theorem OrthogonallyInvariant.closure_le_near_add_angular_integral
    {d : ℕ} (hd : 0 < d) {ν : Measure (Space d)} [IsProbabilityMeasure ν]
    (hν : OrthogonallyInvariant ν) (A : Set (Space d)) (R : ℝ) :
    ν (closure A) ≤ ν (closedBall (0 : Space d) R) +
      ∫⁻ z in cthickening (Real.sqrt d) A \ closedBall (0 : Space d) (R - Real.sqrt d),
        angularBallBound d (Real.sqrt d) z := by
  let F := cthickening (Real.sqrt d) A \ closedBall (0 : Space d) (R - Real.sqrt d)
  have hr : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hmass : ∀ x ∈ closure A \ closedBall (0 : Space d) R,
      1 ≤ volume (F ∩ ball x (Real.sqrt d)) := by
    intro x hx
    have hsub : ball x (Real.sqrt d) ⊆ F := by
      intro z hz
      refine ⟨?_, ?_⟩
      · have h := mem_cthickening_of_dist_le z x (Real.sqrt d) (closure A) hx.1
          (mem_ball.mp hz).le
        simpa only [cthickening_closure] using h
      · have hR : R < ‖x‖ := by
          simpa only [mem_closedBall, dist_zero_right, not_le] using hx.2
        have hdiff := (le_abs_self (‖x‖ - ‖z‖)).trans (abs_norm_sub_norm_le x z)
        have hdist : dist z x < Real.sqrt d := mem_ball.mp hz
        rw [← dist_eq_norm, dist_comm x z] at hdiff
        simp only [mem_closedBall, dist_zero_right, not_le]
        linarith
    rw [inter_eq_right.mpr hsub]
    exact one_le_volume_sqrt_dim_ball hd x
  have hfar := measure_set_le_lintegral_ball ν
    (isClosed_closure.measurableSet.diff measurableSet_closedBall) F (Real.sqrt d) hmass
  have hcover : closure A ⊆ closedBall (0 : Space d) R ∪
      (closure A \ closedBall (0 : Space d) R) := by
    intro x hx
    by_cases hb : x ∈ closedBall (0 : Space d) R
    · exact Or.inl hb
    · exact Or.inr ⟨hx, hb⟩
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (hfar.trans (lintegral_mono (fun z => hν.ball_le_radialBand_ratio z hr)))))

theorem RadialH1.transition_closedBall_le {d : ℕ} {law : Parameters.FreshLaw d}
    {T : ℝ} (hH1 : RadialH1 law T) {t : ℕ} (ht : 1 ≤ t) (hT : (t : ℝ) ≤ T) :
    transitionLaw law t 0 (closedBall (0 : Space d) ((t : ℝ) ^ (1 / 4 : ℝ))) ≤
      ENNReal.ofReal ((t : ℝ) ^ (-10 : ℝ)) := by
  rw [transitionLaw_apply _ _ _ measurableSet_closedBall]
  change law 0 {w | dist (w t) 0 ≤ (t : ℝ) ^ (1 / 4 : ℝ)} ≤ _
  simpa only [dist_zero_right] using hH1 t ht hT

/-- Actual-model history control from the radial H1 in the sketch. The near
probability is paid once, rather than once for each covering ball. -/
theorem UnitPoissonCountLaw.radialH1_transition_closure_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    {t : ℕ} (ht : 1 ≤ t) (hT : (t : ℝ) ≤ T) (A : Set (Space d)) :
    transitionLaw (poissonGreedyLaw μ config) t 0 (closure A) ≤
      ENNReal.ofReal ((t : ℝ) ^ (-10 : ℝ)) +
        ∫⁻ z in cthickening (Real.sqrt d) A \
          closedBall (0 : Space d) ((t : ℝ) ^ (1 / 4 : ℝ) - Real.sqrt d),
          angularBallBound d (Real.sqrt d) z := by
  have : IsProbabilityMeasure (poissonGreedyLaw μ config 0) := hProcess.greedyLaw_isProbabilityMeasure 0
  have : IsProbabilityMeasure (transitionLaw (poissonGreedyLaw μ config) t 0) :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply t).aemeasurable
  exact ((hProcess.transitionLaw_orthogonallyInvariant hd t).closure_le_near_add_angular_integral
    hd A ((t : ℝ) ^ (1 / 4 : ℝ))).trans (add_le_add (hH1.transition_closedBall_le ht hT) le_rfl)

end Capacity
