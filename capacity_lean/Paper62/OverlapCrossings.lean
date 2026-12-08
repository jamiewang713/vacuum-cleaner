import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Geometric iteration of overlap trials. The first crossing of a
level is observed at a completed search. A one-step overshoot of at
most one leaves at least one further unit to reach the next even level. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity.Paper62
variable {Ω : Type*} [MeasurableSpace Ω]

def overlapCrossing (V : ℕ → Ω → ℝ) (G : ℕ → Set Ω) (t k a : ℕ) :=
  {w | t ≤ a ∧ w ∈ G a ∧ 2*k ≤ V a w ∧ ∀ i, t ≤ i → i < a → V i w < 2*k}

theorem overlapCrossing_measurable {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    {G : ℕ → Set Ω} (hG : ∀ i, MeasurableSet (G i)) (t k a : ℕ) :
    MeasurableSet (overlapCrossing V G t k a) := by
  unfold overlapCrossing
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (by by_cases h : t ≤ a <;> simp [h] : MeasurableSet {w : Ω | t ≤ a}).inter
    ((hG a).inter ((measurableSet_le measurable_const (hV a)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_lt (hV i) measurable_const)))

omit [MeasurableSpace Ω] in
private theorem crossing_of_hit {V : ℕ → Ω → ℝ} {G : ℕ → Set Ω} (hG : Antitone G)
    {t k i : ℕ} {w : Ω} (hti : t ≤ i) (hw : w ∈ G i) (hh : 2*k ≤ V i w) :
    ∃ a ≤ i, w ∈ overlapCrossing V G t k a := by
  have he : ∃ j : ℕ, t ≤ j ∧ 2*k ≤ V j w := ⟨i,hti,hh⟩
  have ha := Nat.find_min' he (show t ≤ i ∧ 2*k ≤ V i w from ⟨hti,hh⟩)
  refine ⟨Nat.find he,ha,(Nat.find_spec he).1,hG ha hw,(Nat.find_spec he).2,?_⟩
  intro j hj hja
  exact lt_of_not_ge fun h => Nat.find_min he hja ⟨hj,h⟩

theorem overlap_crossing_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (t S : ℕ) (ht : t ≤ S)
    (V : ℕ → Ω → ℝ) (hV : ∀ i, Measurable (V i)) (G : ℕ → Set Ω) (mG : ∀ i, MeasurableSet (G i))
    (hG : Antitone G) (mono : ∀ w, Monotone (fun i => V i w)) (start : ∀ w, V t w = 0)
    (step : ∀ a, t ≤ a → ∀ w ∈ G (a+1), V (a+1) w ≤ V a w + 1)
    (p : ℝ≥0∞) (trial : ∀ k a, t ≤ a → a ≤ S →
      μ (overlapCrossing V G t k a ∩ {w | 1 ≤ V S w - V a w}) ≤ p * μ (overlapCrossing V G t k a))
    (k : ℕ) : μ {w | w ∈ G S ∧ 2*k ≤ V S w} ≤ p^k := by
  let I := Finset.Icc t S
  let C := overlapCrossing V G t
  have bound (j : ℕ) : μ (⋃ a ∈ I, C j a) ≤ p^j := by
    induction j with
    | zero => simpa only [pow_zero] using (prob_le_one : μ (⋃ a ∈ I, C 0 a) ≤ 1)
    | succ j ih =>
      let R (a : ℕ) := C j a ∩ {w | 1 ≤ V S w - V a w}
      have sub : (⋃ b ∈ I, C (j+1) b) ⊆ ⋃ a ∈ I, R a := by
        intro w hw
        obtain ⟨b,hb,hcross⟩ := mem_iUnion₂.mp hw
        obtain ⟨htb,gb,high,_⟩ := hcross
        have hbs := (Finset.mem_Icc.mp hb).2
        have hh : 2*(j:ℝ) ≤ V b w := by push_cast at high; linarith
        obtain ⟨a,hab,ha⟩ := crossing_of_hit hG htb gb hh
        have small : V a w ≤ 2*j+1 := by
          by_cases atStart : a = t
          · rw [atStart,start]; positivity
          · obtain ⟨hta,ga,_,before⟩ := ha
            have he : a-1+1 = a := by omega
            have hlarge := step (a-1) (by omega) w (he.symm ▸ ga)
            rw [he] at hlarge
            linarith [before (a-1) (by omega) (by omega)]
        refine mem_iUnion₂.mpr ⟨a,Finset.mem_Icc.mpr ⟨ha.1,hab.trans hbs⟩,ha,?_⟩
        have h := mono w hbs
        change V b w ≤ V S w at h
        change 1 ≤ V S w - V a w
        push_cast at high
        linarith
      have hsum := (measure_biUnion_finset_le (μ := μ) I R).trans (Finset.sum_le_sum
        (fun a ha => trial j a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2))
      have disj : (I : Set ℕ).PairwiseDisjoint (C j) := by
        intro a _ b _ hab
        apply disjoint_left.mpr
        intro w ha hb
        rcases lt_or_gt_of_ne hab with h|h
        · exact (hb.2.2.2 a ha.1 h).not_ge ha.2.2.1
        · exact (ha.2.2.2 b hb.1 h).not_ge hb.2.2.1
      rw [← Finset.mul_sum,← measure_biUnion_finset disj (fun a _ => overlapCrossing_measurable hV mG t j a)] at hsum
      exact ((measure_mono sub).trans hsum).trans ((mul_le_mul_right ih p).trans_eq (pow_succ' p j).symm)
  apply (measure_mono ?_).trans (bound k)
  rintro w ⟨hg,hh⟩
  obtain ⟨a,ha,h⟩ := crossing_of_hit hG ht hg hh
  exact mem_iUnion₂.mpr ⟨a,Finset.mem_Icc.mpr ⟨h.1,ha⟩,h⟩

end Capacity.Paper62
