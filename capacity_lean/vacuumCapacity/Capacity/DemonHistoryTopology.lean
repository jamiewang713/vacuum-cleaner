import Capacity.DemonUnexplored

/-! Distance to the full swept history varies continuously with the finite
record. In particular, joint membership in its closure is measurable. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Topology

namespace Capacity
namespace Demon

def historyDistance {d : ℕ} (r : Record d) : ℕ → Space d → ℝ
  | 0, z => dist z (r.2 0)
  | n + 1, z => min (historyDistance r n z)
      (min (dist z (r.2 (n + 1)))
        (max 0 (dist z (r.1 n) - dist (r.1 n) (r.2 (n + 1)))))

theorem infEDist_history {d : ℕ} (r : Record d) (n : ℕ) (z : Space d) :
    infEDist z (history r n) = ENNReal.ofReal (historyDistance r n z) := by
  induction n with
  | zero => simp [history, historyDistance, infEDist_singleton, edist_dist]
  | succ n ih =>
      simp only [history, infEDist_union, ih, infEDist_singleton,
        infEDist_center_ball _ _ dist_nonneg, historyDistance, ENNReal.ofReal_min,
        ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_right, edist_dist]

theorem continuous_historyDistance {d : ℕ} (n : ℕ) :
    Continuous (fun p : Record d × Space d => historyDistance p.1 n p.2) := by
  induction n with
  | zero =>
      exact continuous_snd.dist
        ((continuous_apply 0).comp (continuous_snd.comp continuous_fst))
  | succ n ih =>
      have hc : Continuous (fun p : Record d × Space d => p.1.1 n) := by fun_prop
      have hx : Continuous (fun p : Record d × Space d => p.1.2 (n + 1)) := by fun_prop
      exact ih.min ((continuous_snd.dist hx).min
        (continuous_const.max ((continuous_snd.dist hc).sub (hc.dist hx))))

theorem continuous_infEDist_history {d : ℕ} (n : ℕ) :
    Continuous (fun p : Record d × Space d => infEDist p.2 (history p.1 n)) := by
  simp_rw [infEDist_history]
  exact ENNReal.continuous_ofReal.comp (continuous_historyDistance n)

theorem measurableSet_mem_closure_history {d : ℕ} (n : ℕ) :
    MeasurableSet {p : Record d × Space d | p.2 ∈ closure (history p.1 n)} := by
  simpa only [mem_closure_iff_infEDist_zero] using
    measurableSet_eq_fun (continuous_infEDist_history n).measurable
      (measurable_const (a := (0 : ℝ≥0∞)))

end Demon
end Capacity
