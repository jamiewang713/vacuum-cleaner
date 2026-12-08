import Capacity.FinitePoissonComparison
import Capacity.DemonEarlyHistory
import Capacity.CouplingDiscrepancy

/-! Unconditional finite jump and exit bounds from the proved Poisson/iid
comparison. A jump cap is an event whose failure is paid for explicitly;
it is never an assumption about the cleaner trajectory. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

def finiteJumpEvent {d : ℕ} (N : ℕ) (ρ : ℝ) : Set (Path d) :=
  {v | ∃ i < N, ρ ≤ dist (v i) (v (i + 1))}

theorem measurableSet_finiteJumpEvent {d : ℕ} (N : ℕ) (ρ : ℝ) :
    MeasurableSet (finiteJumpEvent (d := d) N ρ) := by
  unfold finiteJumpEvent
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion (fun i => (by simp : MeasurableSet {v : Path d | i < N}).inter
    (measurableSet_le measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply (i + 1)))))

theorem freezePath_mem_finiteJumpEvent_iff {d : ℕ} (N : ℕ) (ρ : ℝ) (v : Path d) :
    freezePath N v ∈ finiteJumpEvent N ρ ↔ v ∈ finiteJumpEvent N ρ := by
  constructor <;> rintro ⟨i, hi, h⟩ <;> refine ⟨i, hi, ?_⟩ <;>
    simpa only [freezePath, min_eq_left (show i ≤ N by omega),
      min_eq_left (show i + 1 ≤ N by omega)] using h

theorem UnitPoissonCountLaw.finite_jump_probability_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    poissonGreedyLaw μ config start (finiteJumpEvent N ρ) ≤ finiteComparisonError d N ρ := by
  obtain ⟨γ, _, ha, _, he⟩ := hProcess.exists_finite_reference_coupling hd start N hρ
  have hmass : γ (Prod.fst ⁻¹' finiteJumpEvent N ρ) =
      poissonGreedyLaw μ config start (finiteJumpEvent N ρ) := by
    rw [← Measure.map_apply measurable_fst (measurableSet_finiteJumpEvent N ρ), ha,
      Measure.map_apply (measurable_freezePath N) (measurableSet_finiteJumpEvent N ρ)]
    congr 1
    ext v
    exact freezePath_mem_finiteJumpEvent_iff N ρ v
  rw [← hmass]
  exact (measure_mono (show Prod.fst ⁻¹' finiteJumpEvent N ρ ⊆ comparisonBad N ρ from
    fun _ h => Or.inr h)).trans he

theorem path_dist_lt_of_strict_step_cap {d : ℕ} (v : Path d) {N k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hk : 1 ≤ k) (hkN : k ≤ N)
    (hcap : ∀ i < N, dist (v i) (v (i + 1)) < ρ) :
    dist (v k) (v 0) < (N : ℝ) * ρ := by
  have hprev : dist (v (k - 1)) (v 0) ≤ ((k - 1 : ℕ) : ℝ) * ρ := by
    simpa using dist_le_steps_mul v (fun i hi => (hcap i hi).le) (Nat.zero_le (k - 1))
      (show k - 1 ≤ N by omega)
  have hlast := hcap (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, dist_comm] at hlast
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast (show k - 1 + 1 = k by omega)
  have hbound : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have htri := dist_triangle (v k) (v (k - 1)) (v 0)
  nlinarith [mul_le_mul_of_nonneg_right hbound hρ.le]

theorem UnitPoissonCountLaw.greedyLaw_starts_ae
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (start : Space d) :
    ∀ᵐ v ∂poissonGreedyLaw μ config start, v 0 = start := by
  change ∀ᵐ v ∂μ.map (fun ω => greedyPath (config ω).1 start), v 0 = start
  apply (ae_map_iff (hProcess.greedyPath_aemeasurable start)
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mpr
  exact Filter.Eventually.of_forall (fun _ => greedyPath_zero _ _)

theorem UnitPoissonCountLaw.finite_ball_exit_probability_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    poissonGreedyLaw μ config start (finiteVisit (ball start ((N : ℝ) * ρ))ᶜ N) ≤
      finiteComparisonError d N ρ := by
  have hsub : finiteVisit (ball start ((N : ℝ) * ρ))ᶜ N ≤ᵐ[poissonGreedyLaw μ config start]
      finiteJumpEvent N ρ := by
    filter_upwards [hProcess.greedyLaw_starts_ae start] with v hv
    rintro ⟨i, hi, hout⟩
    by_contra hbad
    have hcap : ∀ j < N, dist (v j) (v (j + 1)) < ρ :=
      fun j hj => lt_of_not_ge (fun h => hbad ⟨j, hj, h⟩)
    apply hout
    rw [mem_ball, ← hv]
    exact path_dist_lt_of_strict_step_cap v hρ (by omega)
      (by have := Finset.mem_range.mp hi; omega) hcap
  exact (measure_mono_ae hsub).trans (hProcess.finite_jump_probability_le hd start N hρ)

/-- The early history-return bound now has no unevaluated exit probability. -/
theorem UnitPoissonCountLaw.demon_early_history_explicit_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (r : Demon.Record d) (n N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    poissonGreedyLaw μ config 0 {w | (r, w) ∈ Demon.historyHitTest n N} ≤
      volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (Demon.history r n)) +
        finiteComparisonError d N ρ :=
  (hProcess.demon_early_history_return_le hd r n N ((N : ℝ) * ρ)).trans
    (add_le_add le_rfl (hProcess.finite_ball_exit_probability_le hd (r.2 n) N hρ))

end Capacity
