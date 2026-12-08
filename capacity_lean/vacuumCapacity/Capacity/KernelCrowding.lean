import Capacity.CellGeometry
import Capacity.MeshScales
import Capacity.TransitionLaw
import Capacity.KernelSeries

/-! The analytical kernel crowding estimate of Lemma 11 for a translated origin path law.
The input is precisely H1. No crowding estimate is assumed. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Capacity

def cellKernelConstant (C : ℝ) : ℝ := Real.exp 4800 * max 1 C

theorem cellKernelConstant_ge_one (C : ℝ) : 1 ≤ cellKernelConstant C := by
  have hexp : 1 ≤ Real.exp 4800 := Real.one_le_exp (by norm_num)
  exact one_le_mul_of_one_le_of_one_le hexp (le_max_left _ _)

namespace Parameters

def integratedCellKernel {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (E : Set (Space d)) (t : ℕ) (k : GridIndex d) : ℝ≥0∞ :=
  ∫⁻ u in E, transitionLaw law t u (p.cell k)

theorem transition_cell_le {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < p.T) (u : Space d) (k : GridIndex d) :
    transitionLaw law t u (p.cell k) ≤
      ENNReal.ofReal (cellKernelConstant C * p.delta ^ d * timeDecay d t) := by
  have hδ := p.delta_pos_of_admissible hp
  have hd : 0 < d := lt_trans (by decide : 0 < 3) hp.1
  have hcover := measure_closedCube_le_ball_bound hd (transitionLaw law t u)
    (p.gridCenter k) p.delta (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t))
    (hH1.transition_ball_le ht htT u)
  have hcount : (((⌊p.delta⌋₊ + 1) ^ d : ℕ) : ℝ) * C ≤
      cellKernelConstant C * p.delta ^ d := by
    calc
      _ ≤ (((⌊p.delta⌋₊ + 1) ^ d : ℕ) : ℝ) * max 1 C :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ ≤ (Real.exp 4800 * p.delta ^ d) * max 1 C :=
        mul_le_mul_of_nonneg_right (p.cell_cover_count_le hp) (by positivity)
      _ = _ := by dsimp [cellKernelConstant]; ring
  calc
    _ ≤ ((⌊p.delta⌋₊ + 1) ^ d : ℕ) *
        (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t)) := hcover
    _ = ENNReal.ofReal (((((⌊p.delta⌋₊ + 1) ^ d : ℕ) : ℝ) * C) * timeDecay d t) := by
      rw [ENNReal.ofReal_mul' (show 0 ≤ timeDecay d t by unfold timeDecay; positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcount (by unfold timeDecay; positivity))

theorem integratedCellKernel_mass_le {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (μ : Measure (Path d)) [IsProbabilityMeasure μ]
    (E : Set (Space d)) (t : ℕ) (k : GridIndex d) :
    p.integratedCellKernel (translatedFreshLaw μ) E t k ≤ ENNReal.ofReal (p.delta ^ d) := by
  exact (restricted_path_transition_mass_le μ t (p.cell_measurable k) E).trans_eq
    (p.cell_volume (p.delta_pos_of_admissible hp).le k)

theorem integratedCellKernel_time_le {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {law : FreshLaw d} {C U : ℝ} (hH1 : H1 law p.T C)
    {E : Set (Space d)} (hE : volume E ≤ ENNReal.ofReal U)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < p.T) (k : GridIndex d) :
    p.integratedCellKernel law E t k ≤
      ENNReal.ofReal (cellKernelConstant C * p.delta ^ d) *
        ENNReal.ofReal (U * timeDecay d t) := by
  have hδ := p.delta_pos_of_admissible hp
  have hC : 0 ≤ cellKernelConstant C := (by norm_num : (0 : ℝ) ≤ 1).trans
    (cellKernelConstant_ge_one C)
  calc
    _ ≤ ∫⁻ _u in E,
        ENNReal.ofReal (cellKernelConstant C * p.delta ^ d * timeDecay d t) :=
      lintegral_mono (fun u => p.transition_cell_le hp hH1 ht htT u k)
    _ = ENNReal.ofReal (cellKernelConstant C * p.delta ^ d * timeDecay d t) * volume E := by
      simp
    _ ≤ ENNReal.ofReal (cellKernelConstant C * p.delta ^ d * timeDecay d t) *
        ENNReal.ofReal U := mul_le_mul_right hE _
    _ = _ := by
      rw [ENNReal.ofReal_mul (show 0 ≤ cellKernelConstant C * p.delta ^ d by positivity),
        ENNReal.ofReal_mul' (show 0 ≤ timeDecay d t by unfold timeDecay; positivity)]
      ring

theorem integratedCellKernel_min_le {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (μ : Measure (Path d)) [IsProbabilityMeasure μ]
    {C U : ℝ} (hH1 : H1 (translatedFreshLaw μ) p.T C)
    {E : Set (Space d)} (hE : volume E ≤ ENNReal.ofReal U)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < p.T) (k : GridIndex d) :
    p.integratedCellKernel (translatedFreshLaw μ) E t k ≤
      ENNReal.ofReal (cellKernelConstant C * p.delta ^ d) *
        ENNReal.ofReal (min 1 (U * timeDecay d t)) := by
  have hδ := p.delta_pos_of_admissible hp
  have hC := cellKernelConstant_ge_one C
  by_cases hsmall : U * timeDecay d t ≤ 1
  · rw [min_eq_right hsmall]
    exact p.integratedCellKernel_time_le hp hH1 hE ht htT k
  · rw [min_eq_left (le_of_not_ge hsmall), ENNReal.ofReal_one, mul_one]
    exact (p.integratedCellKernel_mass_le hp μ E t k).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [show 0 ≤ p.delta ^ d by positivity]))

end Parameters
end Capacity
