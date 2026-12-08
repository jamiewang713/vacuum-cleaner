import Capacity.OneStepPoissonCoupling
import Capacity.GreedyPathLaw

/-! Domination of each positive-time endpoint law by volume, derived from
the Poisson count laws. This is not a conditional density hypothesis. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.greedy_endpoint_le_volume {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d) (n : ℕ) :
    μ.map (fun ω => greedyPath (config ω).1 start (n + 1)) ≤ volume := by
  let ν := μ.map (fun ω => greedyPath (config ω).1 start (n + 1))
  have hm : AEMeasurable (fun ω => greedyPath (config ω).1 start (n + 1)) μ :=
    (measurable_pi_apply (n + 1)).comp_aemeasurable (hProcess.greedyPath_aemeasurable start)
  apply Measure.le_iff.mpr
  intro E hE
  let F (k : ℕ) : PoissonWindow d :=
    ⟨E ∩ ball 0 (k : ℝ), hE.inter isOpen_ball.measurableSet,
      isBounded_ball.subset inter_subset_right⟩
  have hcover : (⋃ k, (F k).1) = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact hk.1
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_gt (dist x (0 : Space d))
      exact mem_iUnion.mpr ⟨k, hx, hk⟩
  have hmono : Monotone (fun k => (F k).1) := by
    intro i j hij
    exact inter_subset_inter_right E (ball_subset_ball (by exact_mod_cast hij))
  change ν E ≤ volume E
  rw [← hcover, hmono.measure_iUnion]
  apply iSup_le
  intro k
  change μ.map _ (F k).1 ≤ _
  rw [Measure.map_apply_of_aemeasurable hm (F k).2.1]
  have hsub : {ω | greedyPath (config ω).1 start (n + 1) ∈ (F k).1} ≤ᵐ[μ]
      {ω | ¬ Disjoint (config ω).1 (F k).1} := by
    filter_upwards [hProcess.ae_infinite hd] with ω hi
    intro hx hvoid
    exact Set.disjoint_left.mp hvoid (greedyPath_step_spec (config ω).2 hi start n).1 hx
  exact (measure_mono_ae hsub).trans
    ((hProcess.nonvoid_probability_le_volume (F k)).trans
      (measure_mono (subset_iUnion (fun j : ℕ => (F j).1) k)))

def poissonFirstJumpLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) : Measure (Space d) :=
  μ.map (fun ω => greedyPath (config ω).1 0 1)

theorem UnitPoissonCountLaw.firstJumpLaw_probability {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) :
    IsProbabilityMeasure (poissonFirstJumpLaw μ config) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hm : AEMeasurable (fun ω => greedyPath (config ω).1 0 1) μ :=
    (measurable_pi_apply 1).comp_aemeasurable (hProcess.greedyPath_aemeasurable 0)
  exact Measure.isProbabilityMeasure_map hm

theorem UnitPoissonCountLaw.firstJumpLaw_le_volume {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) :
    poissonFirstJumpLaw μ config ≤ volume :=
  hProcess.greedy_endpoint_le_volume hd 0 0

theorem UnitPoissonCountLaw.firstJumpLaw_tail {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (ρ : ℝ) :
    poissonFirstJumpLaw μ config (ball (0 : Space d) ρ)ᶜ =
      ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal)) := by
  have hm : AEMeasurable (fun ω => greedyPath (config ω).1 0 1) μ :=
    (measurable_pi_apply 1).comp_aemeasurable (hProcess.greedyPath_aemeasurable 0)
  rw [poissonFirstJumpLaw, Measure.map_apply_of_aemeasurable hm
    isOpen_ball.measurableSet.compl]
  simpa only [Set.preimage, Set.mem_compl_iff, mem_ball, not_lt, dist_comm] using
    hProcess.first_greedy_jump_tail hd (0 : Space d) ρ

end Capacity
