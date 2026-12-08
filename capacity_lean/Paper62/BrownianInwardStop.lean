import Capacity.BrownianVarianceReplacement
import Paper62.BrownianStrongRestart
import Paper62.BrownianHeatOccupation

/-! The first approach to a closed ball, capped at a deterministic horizon,
together with the independent Brownian continuation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace Capacity.Paper62

set_option maxHeartbeats 500000 in
theorem brownian_inward_stop {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (br : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (z : Space d) {r : ℝ} (rp : 0<r) (outside : r<‖z‖) (H : ℝ≥0) :
    ∃ τ : BrownianTrajectory d → ℝ≥0, Measurable τ ∧ (∀ f, τ f≤H) ∧
      (∀ᵐ f ∂Q, (∀ s<τ f, r≤‖z+f s‖) ∧ (τ f<H → ‖z+f (τ f)‖=r)) ∧
      Q.map (fun f => ((τ f,trajectoryBefore (τ f) f),trajectoryAfter (τ f) f)) =
        (Q.map (fun f => (τ f,trajectoryBefore (τ f) f))).prod Q := by
  let a := ‖z‖+1
  let S (t : ℝ≥0) (f : BrownianTrajectory d) := min ‖z+f t‖ a-r
  let τ := brownianIntervalExit S 0 (a+1) H
  have cont (f : BrownianTrajectory d) : Continuous (fun t => S t f) :=
    (((continuous_const.add f.continuous).norm.min continuous_const).sub continuous_const)
  have mS (t : ℝ≥0) : Measurable (S t) := (((measurable_const.add (measurable_trajectory_eval t)).norm.min measurable_const).sub measurable_const)
  have mt : Measurable τ := brownianIntervalExit_measurable mS cont 0 (a+1) H
  have le (f : BrownianTrajectory d) : τ f≤H := brownianIntervalExit_le 0 (a+1) H f
  have past (t : ℝ≥0) : brownianPast S t ≤ euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t := by
    let : MeasurableSpace (BrownianTrajectory d) := euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t
    have m (s : Iic t) : Measurable (S s) := (((measurable_const.add (euclideanBrownianPast_eval (V:=fun u (f : BrownianTrajectory d) => f u) s.property)).norm.min measurable_const).sub measurable_const)
    exact (measurable_pi_lambda _ m).comap_le
  have restart := trajectoryAfter_stopping_restart br (fun f => (τ f:ℝ≥0∞)) (ENNReal.continuous_coe.measurable.comp mt)
    (fun t => by simpa only [ENNReal.coe_le_coe] using past t _ (brownianIntervalExit_stopping cont 0 (a+1) H t))
    (ae_of_all _ fun _ => ENNReal.coe_lt_top)
  refine ⟨τ,mt,le,?_,by simpa only [ENNReal.toNNReal_coe] using restart⟩
  filter_upwards [br.zero_ae] with f zeroF
  have ra : r<a := by dsimp only [a]; linarith only [outside]
  change f 0=0 at zeroF
  have init : 0+S 0 f∈Ioo 0 (a+1) := by
    simp only [S,zeroF,add_zero,zero_add,min_eq_left (by dsimp only [a]; linarith : ‖z‖≤a)]; exact ⟨by linarith,by dsimp only [a]; linarith⟩
  refine ⟨?_,?_⟩
  · intro s before
    by_contra! near
    have mem : 0+S s f∉Ioo 0 (a+1) := by
      intro h; have := h.1; dsimp only [S,zero_add] at this
      linarith only [this,min_le_left ‖z+f s‖ a,near]
    have earlier : τ f≤s := (brownianIntervalExit_le_iff cont 0 (a+1) (before.trans_le (le f)) f).mpr
      ⟨s,⟨zero_le,le_rfl⟩,mem⟩
    exact before.not_ge earlier
  · intro hit
    have cut := brownianIntervalExit_terminal_boundary cont 0 (a+1) H f init hit
    change 0+(min ‖z+f (τ f)‖ a-r)=0 ∨ 0+(min ‖z+f (τ f)‖ a-r)=a+1 at cut
    rcases cut with lo|hi
    · rcases le_total ‖z+f (τ f)‖ a with low|high
      · rw [min_eq_left low] at lo; linarith only [lo]
      · rw [min_eq_right high] at lo; linarith only [lo,ra]
    · linarith only [hi,min_le_right ‖z+f (τ f)‖ a,rp]

end Capacity.Paper62
