import Paper62.BrownianCountableLaw

/-! Consistent finite evaluations of the countable Brownian array.
The law is unique and is preserved by any reindexing, including repetitions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped NNReal

namespace Capacity.Paper62

def BrownianArrayLaw (t : ℕ → ℝ≥0) (Q : Measure (ℕ → ℝ)) : Prop :=
  ∀ (B : Type) [Fintype B] (i : B → ℕ) (I : Finset ℝ≥0) (h : ∀ b, t (i b) ∈ I),
    Q.map (fun x b => x (i b)) =
      (BrownianReal.projectiveFamily I).map (fun v b => v ⟨t (i b),h b⟩)

theorem exists_brownian_array_law (t : ℕ → ℝ≥0) :
    ∃ Q : Measure (ℕ → ℝ), IsProbabilityMeasure Q ∧ BrownianArrayLaw t Q := by
  obtain ⟨Q,hQ,hpre⟩ := brownian_countable_observations t
  refine ⟨Q,hQ,?_⟩
  intro B _ i I h
  let n := univ.sup i
  let S := (Iic n).image t
  let J := S ∪ I
  have hi (b : B) : i b ∈ Iic n := mem_Iic.mpr (le_sup (mem_univ b))
  let pick (v : Iic n → ℝ) (b : B) := v ⟨i b,hi b⟩
  have mp : Measurable pick := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hS : S ⊆ J := subset_union_left
  have hI : I ⊆ J := subset_union_right
  let read (v : S → ℝ) (a : Iic n) := v ⟨t a,mem_image_of_mem _ a.2⟩
  let test (v : I → ℝ) (b : B) := v ⟨t (i b),h b⟩
  have mr : Measurable read := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mt : Measurable test := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  change Q.map (pick ∘ frestrictLe n) = (BrownianReal.projectiveFamily I).map test
  rw [← Measure.map_map mp (measurable_frestrictLe n),hpre n]
  change (((BrownianReal.projectiveFamily S).map read).map pick) = _
  rw [Measure.map_map mp mr,← (BrownianReal.measurePreserving_restrict_projectiveFamily hS).map_eq,
    ← (BrownianReal.measurePreserving_restrict_projectiveFamily hI).map_eq,
    Measure.map_map (mp.comp mr) (Finset.measurable_restrict₂ _),
    Measure.map_map mt (Finset.measurable_restrict₂ _)]
  rfl

theorem BrownianArrayLaw.unique {t : ℕ → ℝ≥0} {Q R : Measure (ℕ → ℝ)} [IsFiniteMeasure R]
    (hQ : BrownianArrayLaw t Q) (hR : BrownianArrayLaw t R) : Q = R := by
  apply IsProjectiveLimit.unique (P := fun I => R.map I.restrict) _ (fun _ => rfl)
  intro I
  let h (b : I) := mem_image_of_mem t b.2
  exact (hQ I Subtype.val (I.image t) h).trans (hR I Subtype.val (I.image t) h).symm

theorem BrownianArrayLaw.reindex {t : ℕ → ℝ≥0} {Q : Measure (ℕ → ℝ)} (hQ : BrownianArrayLaw t Q)
    (g : ℕ → ℕ) : BrownianArrayLaw (t ∘ g) (Q.map (fun x j => x (g j))) := by
  intro B _ i I h
  have mi : Measurable (fun (x : ℕ → ℝ) b => x (i b)) := measurable_pi_lambda _ fun b => measurable_pi_apply (i b)
  have mg : Measurable (fun (x : ℕ → ℝ) j => x (g j)) := measurable_pi_lambda _ fun j => measurable_pi_apply (g j)
  rw [Measure.map_map mi mg]
  exact hQ B (g ∘ i) I h

theorem BrownianArrayLaw.increment {t : ℕ → ℝ≥0} {Q : Measure (ℕ → ℝ)} (hQ : BrownianArrayLaw t Q)
    (i j : ℕ) : HasLaw (fun x => x i-x j) (gaussianReal 0 (nndist (t i) (t j))) Q := by
  let I : Finset ℝ≥0 := {t i,t j}
  let idx (b : Bool) := if b then i else j
  have hi (b : Bool) : t (idx b) ∈ I := by cases b <;> simp [idx,I]
  let a : I := ⟨t i,by simp [I]⟩
  let b : I := ⟨t j,by simp [I]⟩
  let D (v : Bool → ℝ) := v true-v false
  have hm : Measurable D := (measurable_pi_apply true).sub (measurable_pi_apply false)
  have he := congrArg (Measure.map D) (hQ Bool idx I hi)
  have mi : Measurable (fun (x : ℕ → ℝ) c => x (idx c)) := measurable_pi_lambda _ fun c => measurable_pi_apply (idx c)
  have mt : Measurable (fun (v : I → ℝ) c => v ⟨t (idx c),hi c⟩) :=
    measurable_pi_lambda _ fun c => measurable_pi_apply (⟨_,hi c⟩ : I)
  rw [Measure.map_map hm mi,Measure.map_map hm mt] at he
  refine ⟨((measurable_pi_apply i).sub (measurable_pi_apply j)).aemeasurable,?_⟩
  exact he.trans (BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily I a b).map_eq

end Capacity.Paper62
