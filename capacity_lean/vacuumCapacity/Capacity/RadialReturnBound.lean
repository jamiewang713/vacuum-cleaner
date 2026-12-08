import Capacity.AngularVolumeGrowth
import Capacity.KernelSeries

/-! A summable full-history return bound from the manuscript's radial H1.
The required deterministic growth starts at half the radial escape scale.
No spatial H1 premise or restriction on the size of the saved history is used. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

def radialReturnExponent (d : ℕ) : ℝ := (d : ℝ) / 8 - 1 / 4

def radialReturnCoefficient (d : ℕ) : ℝ :=
  angularGrowthCoefficient d (Real.sqrt d) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1)

theorem radialReturnCoefficient_nonneg (d : ℕ) : 0 ≤ radialReturnCoefficient d :=
  mul_nonneg (angularGrowthCoefficient_nonneg d (Real.sqrt_nonneg _)) (by positivity)

theorem radialReturnExponent_gt_one {d : ℕ} (hd : 12 ≤ d) :
    1 < radialReturnExponent d := by
  have hd12 : (12 : ℝ) ≤ d := by exact_mod_cast hd
  unfold radialReturnExponent
  linarith

theorem radial_escape_growth_decay (d : ℕ) {t : ℝ} (ht : 0 < t) :
    (t ^ (1 / 4 : ℝ) / 2) ^ (1 - (d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * t ^ (-radialReturnExponent d) := by
  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul ht.le,
    div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have he : (1 / 4 : ℝ) * (1 - (d : ℝ) / 2) = -radialReturnExponent d := by
    unfold radialReturnExponent
    ring
  rw [he, show -(1 - (d : ℝ) / 2) = (d : ℝ) / 2 - 1 by ring, mul_comm]

theorem UnitPoissonCountLaw.radialH1_transition_growth_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    {t : ℕ} (ht : 1 ≤ t) (hT : (t : ℝ) ≤ T) (A : Set (Space d)) {M : ℝ}
    (hM : 0 ≤ M) (hscale : 4 * Real.sqrt d ≤ (t : ℝ) ^ (1 / 4 : ℝ))
    (hmass : ∀ ρ : ℝ, (t : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ ρ →
      volume (cthickening (Real.sqrt d) A ∩ ball 0 ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    transitionLaw (poissonGreedyLaw μ config) t 0 (closure A) ≤
      ENNReal.ofReal ((t : ℝ) ^ (-10 : ℝ)) +
        ENNReal.ofReal (radialReturnCoefficient d * M * (t : ℝ) ^ (-radialReturnExponent d)) := by
  let h := (t : ℝ) ^ (1 / 4 : ℝ) / 2
  let F := cthickening (Real.sqrt d) A \
    closedBall (0 : Space d) ((t : ℝ) ^ (1 / 4 : ℝ) - Real.sqrt d)
  have hr : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  have hh : 2 * Real.sqrt d ≤ h := by dsimp [h]; linarith
  have hsep : ∀ z ∈ F, h ≤ ‖z‖ := by
    intro z hz
    have hnorm : (t : ℝ) ^ (1 / 4 : ℝ) - Real.sqrt d < ‖z‖ := by
      simpa only [mem_closedBall, dist_zero_right, not_le] using hz.2
    dsimp [h]
    linarith
  have hmassF : ∀ ρ : ℝ, h ≤ ρ → volume (F ∩ ball 0 ρ) ≤
      ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2)) := by
    intro ρ hρ
    exact (measure_mono (inter_subset_inter_left _ sdiff_subset)).trans (hmass ρ hρ)
  have hint := angularBallBound_integral_le_growth hd F hr hh hM hsep hmassF
  apply (hProcess.radialH1_transition_closure_le (by omega) hH1 ht hT A).trans
  apply add_le_add le_rfl
  apply hint.trans_eq
  congr 1
  dsimp [h]
  rw [radial_escape_growth_decay d (by exact_mod_cast (show 0 < t by omega))]
  unfold radialReturnCoefficient
  ring

/-- Uniform in the finite continuation horizon H. The radial near term is
summed once per time, independently of the volume of the old history. -/
theorem UnitPoissonCountLaw.radialH1_late_return_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 12 ≤ d)
    {T : ℝ} (hH1 : RadialH1 (poissonGreedyLaw μ config) T)
    (A : Set (Space d)) {N H : ℕ} {M : ℝ}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) ≤ T) (hM : 0 ≤ M)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hmass : ∀ ρ : ℝ, (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ ρ →
      volume (cthickening (Real.sqrt d) A ∩ ball 0 ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    poissonGreedyLaw μ config 0 {w | ∃ i ∈ Finset.range H, w (i + N + 1) ∈ closure A} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-9 : ℝ) / 9) +
        ENNReal.ofReal (radialReturnCoefficient d * M *
          ((N : ℝ) ^ (1 - radialReturnExponent d) / (radialReturnExponent d - 1))) := by
  let K := radialReturnCoefficient d * M
  have hK : 0 ≤ K := mul_nonneg (radialReturnCoefficient_nonneg d) hM
  have heq : {w : Path d | ∃ i ∈ Finset.range H, w (i + N + 1) ∈ closure A} =
      ⋃ i ∈ Finset.range H, (fun w : Path d => w (i + N + 1)) ⁻¹' closure A := by ext w; simp
  rw [heq]
  calc
    _ ≤ ∑ i ∈ Finset.range H,
        poissonGreedyLaw μ config 0 ((fun w => w (i + N + 1)) ⁻¹' closure A) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range H,
        (ENNReal.ofReal (((i + N + 1 : ℕ) : ℝ) ^ (-10 : ℝ)) +
          ENNReal.ofReal (K * ((i + N + 1 : ℕ) : ℝ) ^ (-radialReturnExponent d))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiH := Finset.mem_range.mp hi
      have hNt : (N : ℝ) ≤ (i + N + 1 : ℕ) := by exact_mod_cast (show N ≤ i + N + 1 by omega)
      have hrad := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ N) hNt (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← transitionLaw_apply _ _ _ isClosed_closure.measurableSet]
      exact hProcess.radialH1_transition_growth_le (by omega) hH1 (by omega)
        ((show ((i + N + 1 : ℕ) : ℝ) ≤ (N + H : ℕ) by exact_mod_cast (show i + N + 1 ≤ N + H by omega)).trans hT)
        A hM (hscale.trans hrad) (fun ρ hρ => hmass ρ ((div_le_div_of_nonneg_right hrad (by norm_num)).trans hρ))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range H, ((i + N + 1 : ℕ) : ℝ) ^ (-10 : ℝ)) +
        ENNReal.ofReal K * ENNReal.ofReal
          (∑ i ∈ Finset.range H, ((i + N + 1 : ℕ) : ℝ) ^ (-radialReturnExponent d)) := by
      rw [Finset.sum_add_distrib]
      simp_rw [ENNReal.ofReal_mul hK]
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    _ ≤ _ := by
      apply add_le_add
      · apply ENNReal.ofReal_le_ofReal
        convert rpow_tail_sum_le (by norm_num : (1 : ℝ) < 10) hN H using 1
        norm_num
      · rw [ENNReal.ofReal_mul hK]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
          (rpow_tail_sum_le (radialReturnExponent_gt_one hd) hN H))

end Capacity
