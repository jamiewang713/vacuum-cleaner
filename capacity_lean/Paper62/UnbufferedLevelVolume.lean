import Paper62.EscapeActive
import Paper62.MarkedQueryTotals

/-! Charging a superlevel set of the unbuffered capacity to the marked
new volume at first exposure, including partial final sweeps. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def unbufferedLevel (μ : Measure Ω) (cfg : Ω → Configuration d) (D U Q A : Set (Space d))
    (m H : ℕ) (p : ℝ≥0∞) : Set (Space d) :=
  {z ∈ A ∩ Q | p ≤ escapeProbability μ cfg D U Q A m H z}

/-- Points in the new superlevel set were already counted or were active
at the first shell that tested them. Only boundary points can be outside
the search domain; they have zero volume under the stated hypothesis. -/
theorem unbuffered_level_volume_step (μ : Measure Ω) (cfg : Ω → Configuration d)
    (D U Q : Set (Space d)) (hd : volume (frontier D) = 0) (m H : ℕ) (p : ℝ≥0∞) {n : ℕ}
    (h : QueryHistory d n) (c : Space d) (r : ℝ) :
    let A := completedSweep D h
    let B := prospectiveSweep D h c r
    let W := unseenRegion D h ∩ unbufferedActive μ cfg D U Q m H p h c
    volume (unbufferedLevel μ cfg D U Q B m H p) ≤ volume (unbufferedLevel μ cfg D U Q A m H p) +
      volume (W ∩ closedBall c r) := by
  intro A B W
  let level := fun S => unbufferedLevel μ cfg D U Q S m H p
  have cover : level B ⊆ (level A ∪ (W ∩ closedBall c r)) ∪ frontier D := by
    rintro z ⟨⟨hz,hQ⟩,hq⟩
    by_cases ha : z ∈ A
    · exact Or.inl (Or.inl ⟨⟨ha,hQ⟩,hq.trans (escapeProbability_antitone μ cfg D U Q m H z
        (show A ⊆ B from subset_union_left))⟩)
    · have hy : z ∈ closure D ∩ closedBall c r := hz.resolve_left ha
      by_cases hin : z ∈ D
      · have hu : z ∈ unseenRegion D h := unseenRegion_eq_diff_completedSweep D h ▸ ⟨hin,ha⟩
        have hs : prospectiveSweep D h c (dist c z) ⊆ B := union_subset_union_right _
          (inter_subset_inter_right _ (closedBall_subset_closedBall ((dist_comm c z).trans_le hy.2)))
        exact Or.inl (Or.inr ⟨⟨hu,hQ,hq.trans (escapeProbability_antitone μ cfg D U Q m H z hs)⟩,hy.2⟩)
      · exact Or.inr ⟨hy.1,fun hi => hin (interior_subset hi)⟩
  exact (measure_mono cover).trans ((measure_union_le _ _).trans (by
    rw [hd,add_zero]
    exact measure_union_le _ _))

theorem markedTotals_volume_nonneg {E : Type*} (D : Set (Space d)) (mark : QueryMark d E)
    (n : ℕ) (s : E × QueryHistory d n) : 0 ≤ (markedTotals D mark n s).1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (ih _) measureReal_nonneg

namespace ProtectedPolicy

theorem unbuffered_level_volume_le_active {E : Type*} [MeasurableSpace E] (μ : Measure Ω) (cfg : Ω → Configuration d)
    {D : Set (Space d)} (hb : Bornology.IsBounded D) (hd : volume (frontier D) = 0) (U Q : Set (Space d))
    (π : ProtectedPolicy d D E) (m H : ℕ) (p : ℝ≥0∞) (e : E) (q : Configuration d) (n : ℕ) :
    let mark : QueryMark d E := fun k s => unbufferedActive μ cfg D U Q m H p s.2 (π.action k s).1
    let h := π.history e q n
    volume (unbufferedLevel μ cfg D U Q (completedSweep D h) m H p) ≤
      ENNReal.ofReal (markedTotals D mark n (e,h)).1 := by
  intro mark
  induction n with
  | zero => simp [completedSweep,unbufferedLevel,markedTotals]
  | succ n ih =>
    let h := π.history e q n
    let a := π.observe n e h q
    let c := (π.action n (e,h)).1
    have he : a.center = c := by
      change (queryRecord c (π.action n (e,h)).2 (protectedSearch (unseenRegion D h) c (π.action n (e,h)).2 q)).center = c
      cases protectedSearch (unseenRegion D h) c (π.action n (e,h)).2 q <;> rfl
    let W := newlyMarked D mark (e,h) ∩ closedBall a.center a.radius
    have hf : volume W ≠ ∞ := (hb.subset (fun z (hz : z ∈ W) => hz.1.1.1)).measure_lt_top.ne
    change volume (unbufferedLevel μ cfg D U Q (completedSweep D (Fin.snoc h a)) m H p) ≤
      ENNReal.ofReal (markedTotals D mark (n+1) (e,Fin.snoc h a)).1
    rw [completedSweep_snoc,markedTotals_snoc]
    change _ ≤ ENNReal.ofReal ((markedTotals D mark n (e,h)).1 + volume.real W)
    rw [ENNReal.ofReal_add (markedTotals_volume_nonneg ..) measureReal_nonneg,Measure.real,ENNReal.ofReal_toReal hf]
    apply (unbuffered_level_volume_step μ cfg D U Q hd m H p h a.center a.radius).trans
    apply add_le_add ih
    simp only [W,newlyMarked,mark,he,c,le_refl]

end ProtectedPolicy
end Capacity.Paper62
