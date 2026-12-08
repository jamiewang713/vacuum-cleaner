import Capacity.RotationalSubgaussian
import Capacity.NormalizedBallRadii
import Capacity.FiniteIncrementPath

/-! The actual Poisson first jump, truncated by replacing a long jump by
zero, has dimension-free subgaussian unit projections. This is a derived
property of the Poisson count model, not an extra distributional premise. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Classical

namespace Capacity

def truncateJump {d : ℕ} (ρ : ℝ) (y : Space d) : Space d :=
  if ‖y‖ ≤ ρ then y else 0

theorem measurable_truncateJump {d : ℕ} (ρ : ℝ) :
    Measurable (truncateJump (d := d) ρ) :=
  measurable_id.ite (measurableSet_le measurable_norm measurable_const) measurable_const

theorem truncateJump_norm_le {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (y : Space d) :
    ‖truncateJump ρ y‖ ≤ ρ := by
  by_cases h : ‖y‖ ≤ ρ <;> simp [truncateJump, h, hρ]

theorem truncateJump_isometry {d : ℕ} (ρ : ℝ) (T : Space d ≃ₗᵢ[ℝ] Space d)
    (y : Space d) : truncateJump ρ (T y) = T (truncateJump ρ y) := by
  simp only [truncateJump, T.norm_map]
  split <;> simp_all

def truncatedFirstJumpLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (ρ : ℝ) : Measure (Space d) :=
  (poissonFirstJumpLaw μ config).map (truncateJump ρ)

theorem UnitPoissonCountLaw.truncatedFirstJumpLaw_probability
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config) (ρ : ℝ) :
    IsProbabilityMeasure (truncatedFirstJumpLaw μ config ρ) := by
  have := hProcess.firstJumpLaw_probability
  exact Measure.isProbabilityMeasure_map (measurable_truncateJump ρ).aemeasurable

theorem UnitPoissonCountLaw.truncatedFirstJumpLaw_isometry
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (ρ : ℝ) (T : Space d ≃ₗᵢ[ℝ] Space d) :
    (truncatedFirstJumpLaw μ config ρ).map T = truncatedFirstJumpLaw μ config ρ := by
  unfold truncatedFirstJumpLaw
  rw [Measure.map_map T.continuous.measurable (measurable_truncateJump ρ)]
  have hcomm : T ∘ truncateJump ρ = truncateJump ρ ∘ T := by
    funext y
    exact (truncateJump_isometry ρ T y).symm
  rw [hcomm, ← Measure.map_map (measurable_truncateJump ρ) T.continuous.measurable,
    hProcess.firstJumpLaw_isometry hd T]

theorem UnitPoissonCountLaw.truncated_projection_subgaussian
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρd : ρ ^ 2 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) :
    HasSubgaussianMGF (fun y => ⟪e, y⟫) 1 (truncatedFirstJumpLaw μ config ρ) := by
  have := hProcess.truncatedFirstJumpLaw_probability ρ
  apply rotational_bounded_projection_subgaussian hd _
    (hProcess.truncatedFirstJumpLaw_isometry hd ρ) _ he
  apply (ae_map_iff (measurable_truncateJump ρ).aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)).mpr
  exact Filter.Eventually.of_forall (fun y =>
    ((sq_le_sq₀ (norm_nonneg _) hρ).mpr (truncateJump_norm_le hρ y)).trans hρd)

/-- A single exceptional long jump is charged by the original Poisson
radius-tail bound, with no change to the underlying cleaner law. -/
theorem UnitPoissonCountLaw.truncateJump_disagreement_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (ρ : ℝ) :
    poissonFirstJumpLaw μ config {y | truncateJump ρ y ≠ y} ≤
      ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal)) := by
  apply le_trans (measure_mono (show {y : Space d | truncateJump ρ y ≠ y} ⊆
      {y | ρ ≤ ‖y‖} from fun y hy => by
        by_contra h
        change ¬ρ ≤ ‖y‖ at h
        exact hy (by simp [truncateJump, (lt_of_not_ge h).le])))
  simpa only [Set.compl_ofPred, Metric.ball, dist_zero_right, not_lt] using
    (hProcess.firstJumpLaw_tail hd ρ).le

theorem iid_unit_projection_subgaussian {d n : ℕ}
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (e : Space d)
    (h : HasSubgaussianMGF (fun y => ⟪e, y⟫) 1 ν) :
    HasSubgaussianMGF (fun x : Fin n → Space d => ⟪e, finitePartialSum x n⟫)
      (n : ℝ≥0) (Measure.pi (fun _ : Fin n => ν)) := by
  have hi : iIndepFun (fun (i : Fin n) (x : Fin n → Space d) => ⟪e, x i⟫)
      (Measure.pi (fun _ : Fin n => ν)) :=
    iIndepFun_pi (fun _ => (show Measurable (fun y : Space d => ⟪e, y⟫) by fun_prop).aemeasurable)
  have hs (i : Fin n) : HasSubgaussianMGF (fun x : Fin n → Space d => ⟪e, x i⟫)
      1 (Measure.pi (fun _ : Fin n => ν)) := by
    have heval := (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
    have hh : HasSubgaussianMGF (fun y => ⟪e, y⟫) 1
        ((Measure.pi (fun _ : Fin n => ν)).map (fun x => x i)) := by rwa [heval]
    exact hh.of_map (measurable_pi_apply i).aemeasurable
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hi
    (s := Finset.univ) (c := fun _ : Fin n => (1 : ℝ≥0)) (fun i _ => hs i)
  simpa [finitePartialSum_eq_sum _ le_rfl, inner_sum] using hsum

/-- Hoeffding bound for an arbitrary unit projection of an actual iid
truncated Poisson sum. The variance proxy is n, not d*n. -/
theorem UnitPoissonCountLaw.truncated_sum_projection_tail
    {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρd : ρ ^ 2 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) {b : ℝ} (hb : 0 ≤ b) :
    (Measure.pi (fun _ : Fin n => truncatedFirstJumpLaw μ config ρ)).real
        {x | b ≤ ⟪e, finitePartialSum x n⟫} ≤ Real.exp (-b ^ 2 / (2 * n)) := by
  have := hProcess.truncatedFirstJumpLaw_probability ρ
  have h := iid_unit_projection_subgaussian (n := n) (truncatedFirstJumpLaw μ config ρ)
    e (hProcess.truncated_projection_subgaussian hd hρ hρd he)
  simpa using h.measure_ge_le hb

end Capacity
