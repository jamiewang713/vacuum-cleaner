import Capacity.ConditionalJumpLaw
import Capacity.FinitePoissonExit

/-! A jump estimate on any deterministic time window, with a linear Poisson
void cost and an explicit fresh-volume-deficit event. All earlier history
is retained, even though only jumps in the requested window are charged. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem measurable_freshJumpVolume {d : ℕ} (n : ℕ) (ρ : ℝ) :
    Measurable (freshJumpVolume (d := d) n ρ) := by
  have hb : MeasurableSet {p : Path d × Space d | p.2 ∈ ball (p.1 n) ρ} :=
    measurableSet_lt (measurable_snd.dist ((measurable_pi_apply n).comp measurable_fst)) measurable_const
  have hh : MeasurableSet {p : Path d × Space d | p.2 ∈ closure (pathHistory p.1 n)} := by
    simpa only [mem_closure_iff_infEDist_zero] using
      measurableSet_eq_fun (continuous_infEDist_pathHistory n).measurable
        (measurable_const (a := (0 : ℝ≥0∞)))
  exact (measurable_measure_prodMk_left (hb.diff hh)).ennreal_toReal

theorem freshJumpVolume_freeze {d : ℕ} (n : ℕ) (ρ : ℝ) (v : Path d) :
    freshJumpVolume n ρ (freezePath n v) = freshJumpVolume n ρ v := by
  have hx : freezePath n v n = v n := by simp only [freezePath, min_self]
  have hh : pathHistory (freezePath n v) n = pathHistory v n := pathHistory_frozen v n
  simp only [freshJumpVolume, hx, hh]

def jumpWindow {d : ℕ} (b N : ℕ) (ρ : ℝ) : Set (Path d) :=
  {v | ∃ i < N, ρ ≤ dist (v (b + i)) (v (b + i + 1))}

def freshVolumeDeficit {d : ℕ} (b N : ℕ) (ρ a : ℝ) : Set (Path d) :=
  {v | ∃ i < N, freshJumpVolume (b + i) ρ v < a}

theorem measurableSet_jumpWindow {d : ℕ} (b N : ℕ) (ρ : ℝ) :
    MeasurableSet (jumpWindow (d := d) b N ρ) := by
  unfold jumpWindow
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion (fun i => (by simp : MeasurableSet {v : Path d | i < N}).inter
    (measurableSet_le measurable_const
      ((measurable_pi_apply (b + i)).dist (measurable_pi_apply (b + i + 1)))))

theorem measurableSet_freshVolumeDeficit {d : ℕ} (b N : ℕ) (ρ a : ℝ) :
    MeasurableSet (freshVolumeDeficit (d := d) b N ρ a) := by
  unfold freshVolumeDeficit
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion (fun i => (by simp : MeasurableSet {v : Path d | i < N}).inter
    (measurableSet_lt (measurable_freshJumpVolume (b + i) ρ) measurable_const))

theorem UnitPoissonCountLaw.fresh_volume_jump_tail_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) (ρ a : ℝ) :
    poissonGreedyLaw μ config start {v | a ≤ freshJumpVolume n ρ v ∧
      ρ ≤ dist (v n) (v (n + 1))} ≤ ENNReal.ofReal (Real.exp (-a)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let P : Set (Path d) := {v | a ≤ freshJumpVolume n ρ v}
  have hP : MeasurableSet P := measurableSet_le measurable_const (measurable_freshJumpVolume n ρ)
  have hA : MeasurableSet {v : Path d | a ≤ freshJumpVolume n ρ v ∧
      ρ ≤ dist (v n) (v (n + 1))} := hP.inter
    (measurableSet_le measurable_const ((measurable_pi_apply n).dist (measurable_pi_apply (n + 1))))
  rw [← (hProcess.greedyPath_hasLaw start).measure_eq hA]
  have he := hProcess.conditional_jump_tail_of_measurable hc hd start n ρ hP
  have heq : {ω | greedyPrefix start n (config ω) ∈ P ∧
      ρ ≤ dist (greedyPath (config ω).1 start n) (greedyPath (config ω).1 start (n + 1))} =
      {ω | a ≤ freshJumpVolume n ρ (greedyPath (config ω).1 start) ∧
        ρ ≤ dist (greedyPath (config ω).1 start n) (greedyPath (config ω).1 start (n + 1))} := by
    ext ω
    change (a ≤ freshJumpVolume n ρ (freezePath n (greedyPath (config ω).1 start)) ∧ _) ↔ _
    rw [freshJumpVolume_freeze]
    rfl
  rw [heq] at he
  rw [he]
  calc
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (-a)) ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases hp : greedyPrefix start n (config ω) ∈ P
      · rw [indicator_of_mem hp]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hp))
      · simp only [indicator_of_notMem hp, zero_le]
    _ = _ := by simp

theorem UnitPoissonCountLaw.jump_window_le_fresh_volume_deficit
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (b N : ℕ) (ρ a : ℝ) :
    poissonGreedyLaw μ config start (jumpWindow b N ρ) ≤
      poissonGreedyLaw μ config start (freshVolumeDeficit b N ρ a) +
        (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a)) := by
  let A := fun i : ℕ => {v : Path d | a ≤ freshJumpVolume (b + i) ρ v ∧
    ρ ≤ dist (v (b + i)) (v (b + i + 1))}
  have hsub : jumpWindow b N ρ ⊆ freshVolumeDeficit b N ρ a ∪ ⋃ i ∈ Finset.range N, A i := by
    rintro v ⟨i, hi, hlong⟩
    by_cases hv : a ≤ freshJumpVolume (b + i) ρ v
    · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_range.mpr hi, hv, hlong⟩⟩)
    · exact Or.inl ⟨i, hi, lt_of_not_ge hv⟩
  have hsum : poissonGreedyLaw μ config start (⋃ i ∈ Finset.range N, A i) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a)) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, poissonGreedyLaw μ config start (A i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal (Real.exp (-a)) := by
        exact Finset.sum_le_sum (fun i _ => hProcess.fresh_volume_jump_tail_le hc hd start (b + i) ρ a)
      _ = _ := by simp [nsmul_eq_mul]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hsum))

/-- Fresh volume log(m)+s pays for a union of m void events at cost exp(-s). -/
theorem linear_void_cost_le {m : ℕ} (hm : 0 < m) {a s : ℝ}
    (ha : Real.log (m : ℝ) + s ≤ a) :
    (m : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a)) ≤ ENNReal.ofReal (Real.exp (-s)) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have heq : (m : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a)) =
      ENNReal.ofReal ((m : ℝ) * Real.exp (-a)) := by
    rw [ENNReal.ofReal_mul hmR.le, ENNReal.ofReal_natCast]
  rw [heq]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (m : ℝ) * Real.exp (-(Real.log (m : ℝ) + s)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ha)) hmR.le
    _ = Real.exp (Real.log (m : ℝ)) * Real.exp (-(Real.log (m : ℝ) + s)) := by
      rw [Real.exp_log hmR]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Capacity
