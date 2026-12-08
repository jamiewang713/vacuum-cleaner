import Capacity.RemoteHistoryTransfer
import Capacity.CandidateExitCount

/-! Restore remote obstacles on the common actual path before counting buffered exits.
The probability cost is paid once for the route, with no number-of-cells or number-of-levels
factor. The remaining application must bound the displayed spatial integral for the actual
stopped remote history; no such smallness assumption is inserted here. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Parameters

def remoteBufferedInteraction {d : ℕ} (p : Parameters d) (B : Set (Space d)) : Set (Path d) :=
  {v | ∃ n ∈ Finset.Ioo 0 ⌈p.T⌉₊,
    v n ∈ cthickening (p.L + 2 * (n : ℝ) ^ (4 * p.xi)) B}

def remoteBufferedBound {d : ℕ} (p : Parameters d) (C : ℝ)
    (B : Set (Space d)) (u : Space d) : ℝ≥0∞ :=
  ∑ n ∈ Finset.Ioo 0 ⌈p.T⌉₊,
    ∫⁻ z in cthickening (Real.sqrt d) B,
      ∫⁻ w in ball z (p.L + 2 * (n : ℝ) ^ (4 * p.xi) + 3 * Real.sqrt d),
        ENNReal.ofReal C * spatialTransitionKernel d n u w

theorem measurableSet_remoteBufferedInteraction {d : ℕ} (p : Parameters d)
    (B : Set (Space d)) : MeasurableSet (p.remoteBufferedInteraction B) := by
  simp only [remoteBufferedInteraction, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter
    (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply n))

/-- The local robust route becomes a robust route for the full union after removing
one remote-interaction event. No geometric localization of A or B is needed for this inclusion. -/
theorem robustBufferedRoute_union_of_no_remote {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (A B : Set (Space d)) :
    p.robustBufferedRoute A \ p.remoteBufferedInteraction B ⊆
      p.robustBufferedRoute (A ∪ B) := by
  rintro v ⟨⟨⟨hcontrol, hclear⟩, hroute⟩, hremote⟩
  obtain ⟨hlow, hupp, hjump, hlocal⟩ := hcontrol
  have havoid (n : ℕ) (hn : 1 ≤ n) (hT : (n : ℝ) < p.T) :
      v n ∉ cthickening (p.L + 2 * (n : ℝ) ^ (4 * p.xi)) B := by
    intro hmem
    exact hremote ⟨n, Finset.mem_Ioo.mpr ⟨by omega, Nat.lt_ceil.mpr hT⟩, hmem⟩
  have hNpos : 0 < p.localExitTime :=
    (lastExitWithin_pos v (cthickening p.L A) _).trans_le hupp
  have hfullUpper : lastExitWithin v (cthickening p.L (A ∪ B)) ⌊3 * p.R ^ 2⌋₊ ≤
      p.localExitTime := by
    apply lastExitWithin_le_of_no_late_visits _ _ _ _ hNpos
    intro n hn hJ hmem
    have hT : (n : ℝ) < p.T :=
      ((by exact_mod_cast hJ : (n : ℝ) ≤ ⌊3 * p.R ^ 2⌋₊).trans
        (Nat.floor_le (by positivity))).trans_lt (p.three_R_sq_lt_T hp)
    rw [cthickening_union] at hmem
    rcases hmem with hA | hB
    · exact no_return_after_lastExitWithin (hupp.trans hn) hJ hA
    · exact havoid n (by omega) hT (cthickening_mono (le_add_of_nonneg_right (by positivity)) B hB)
  refine ⟨⟨⟨hlow.trans_le (lastExitWithin_mono v
    (p.obstacle_mono (subset_union_left : A ⊆ A ∪ B)) _), hfullUpper, hjump, hlocal⟩, ?_⟩, hroute⟩
  rintro ⟨n, hn, hT, hmem⟩
  rw [cthickening_union] at hmem
  rcases hmem with hA | hB
  · exact hclear ⟨n, hn, hT, hA⟩
  · have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
    have hexp := Real.add_one_le_exp ((d : ℝ) ^ 2)
    have hr3 : 3 ≤ p.r := by nlinarith [hp.2.2.1]
    have hone : 1 ≤ ⌊p.r ^ 2 / 2⌋₊ := by
      apply Nat.le_floor
      norm_num only [Nat.cast_one]
      nlinarith
    exact havoid n (hone.trans hn) hT hB

theorem remoteBufferedInteraction_le_spatial_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] (B : Set (Space d)) :
    law u (p.remoteBufferedInteraction B) ≤ p.remoteBufferedBound C B u := by
  let I := Finset.Ioo 0 ⌈p.T⌉₊
  let E (n : ℕ) := cthickening (p.L + 2 * (n : ℝ) ^ (4 * p.xi)) B
  have heq : p.remoteBufferedInteraction B = ⋃ n ∈ I, (fun v : Path d => v n) ⁻¹' E n := by
    ext v
    simp [remoteBufferedInteraction, I, E]
  rw [heq]
  apply (measure_biUnion_finset_le I (fun n => (fun v : Path d => v n) ⁻¹' E n)).trans
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hn0, hnT⟩ := Finset.mem_Ioo.mp hn
  rw [← transitionLaw_apply _ _ _ isClosed_cthickening.measurableSet]
  exact hH1.transition_cthickening_le_spatial_integral (by have := hp.1; omega)
    (by omega) (Nat.lt_ceil.mp hnT) u B
    (add_nonneg (zero_le_one.trans (p.admissible_scale_bounds hp).2.1) (by positivity))

/-- Route comparison before the exit count: there is a single remote-history error. -/
theorem robust_route_le_full_add_remote_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] (A B : Set (Space d)) :
    law u (p.robustBufferedRoute A) ≤
      law u (p.robustBufferedRoute (A ∪ B)) + p.remoteBufferedBound C B u := by
  have hsub : p.robustBufferedRoute A ⊆
      p.robustBufferedRoute (A ∪ B) ∪ p.remoteBufferedInteraction B := by
    intro v hv
    by_cases hb : v ∈ p.remoteBufferedInteraction B
    · exact Or.inr hb
    · exact Or.inl (p.robustBufferedRoute_union_of_no_remote hp A B ⟨hv, hb⟩)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (p.remoteBufferedInteraction_le_spatial_bound hp hH1 u B)))

end Capacity.Parameters
