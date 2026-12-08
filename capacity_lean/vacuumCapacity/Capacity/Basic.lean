import Capacity.Definitions

/-! Elementary consequences of the actual escape event and cell-weight definitions. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Parameters

variable {d : ℕ} (p : Parameters d)

theorem delta_pos_of_admissible (h : p.AdmissibleScales) : 0 < p.delta := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (lt_trans (by decide : 0 < 3) h.1)
  have hr : 0 < p.r := (Real.exp_pos _).trans_le h.2.2.1
  dsimp [delta, L]
  positivity

theorem obstacle_mono {A B : Set (Space d)} (h : A ⊆ B) : p.obstacle A ⊆ p.obstacle B :=
  Metric.cthickening_subset_of_subset _ h

theorem escapeEvent_antitone {A B : Set (Space d)} (h : A ⊆ B) :
    p.escapeEvent B ⊆ p.escapeEvent A := by
  intro v hv
  refine ⟨?_, ?_, hv.2.2.1, hv.2.2.2⟩
  · intro n hn hN hnA
    exact hv.1 n hn hN (h hnA)
  · intro n hn hN
    exact lt_of_lt_of_le (hv.2.1 n hn hN) (infEDist_anti h)

theorem escapeWeight_antitone (law : FreshLaw d) {A B : Set (Space d)} (h : A ⊆ B)
    (k : GridIndex d) : p.escapeWeight law B k ≤ p.escapeWeight law A k := by
  apply iSup_mono
  intro z
  apply iSup_mono
  intro _
  exact measure_mono (p.escapeEvent_antitone (p.obstacle_mono h))

theorem escapeWeight_le_one (law : FreshLaw d)
    (hlaw : ∀ z, IsProbabilityMeasure (law z)) (A : Set (Space d)) (k : GridIndex d) :
    p.escapeWeight law A k ≤ 1 := by
  apply iSup_le
  intro z
  apply iSup_le
  intro _
  let := hlaw z
  exact prob_le_one

theorem usableLevel_antitone (law : FreshLaw d) (A : Set (Space d))
    {q q' : ℝ≥0∞} (h : q ≤ q') : p.usableLevel law A q' ⊆ p.usableLevel law A q := by
  intro k hk
  exact ⟨hk.1, h.trans hk.2⟩

end Capacity.Parameters
