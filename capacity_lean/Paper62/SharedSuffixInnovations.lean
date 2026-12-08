import Paper62.SlabPasting

/-! Independent prefixes followed by the same fresh relative innovations at two cuts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Capacity.Paper62

/-- Independence of observables descends to the joint law of a measurable map. -/
theorem indepFun_on_joint_law {X Y A B : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] {M : Measure X} [IsFiniteMeasure M]
    {π : X → Y} (πm : Measurable π) {f : Y → A} {g : Y → B} (mf : Measurable f) (mg : Measurable g)
    (h : IndepFun (f ∘ π) (g ∘ π) M) : IndepFun f g (M.map π) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map mf.aemeasurable mg.aemeasurable,
    Measure.map_map (mf.prodMk mg) πm,Measure.map_map mf πm,Measure.map_map mg πm]
  exact h.map_prod_eq_prod_map_map (mf.comp πm).aemeasurable (mg.comp πm).aemeasurable

private def prefixThenSuffix {Ω : Type*} (a : ℕ) (w : (ℕ → Ω) × (ℕ → Ω)) (j : ℕ) : Ω :=
  if j<a then w.1 j else w.2 (j-a)

private theorem measurable_prefixThenSuffix {Ω : Type*} [MeasurableSpace Ω] (a : ℕ) :
    Measurable (prefixThenSuffix (Ω:=Ω) a) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j<a
  · simp only [prefixThenSuffix,if_pos h]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp only [prefixThenSuffix,if_neg h]
    exact (measurable_pi_apply (j-a)).comp measurable_snd

/-- Each full stream has the product law. Each finite prefix is independent of the
entire other stream, and the two tails agree at every innovation index. -/
theorem shared_suffix_innovations {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : ℕ) :
    let ν := Measure.infinitePi (fun _ : ℕ => μ)
    let P := Measure.pi (fun _ : Fin 3 => ν)
    ∃ L R : (Fin 3 → ℕ → Ω) → ℕ → Ω, MeasurePreserving L P ν ∧ MeasurePreserving R P ν ∧
      IndepFun (fun w => fun j : Fin a => L w j.val) R P ∧
      IndepFun L (fun w => fun j : Fin b => R w j.val) P ∧
      ∀ w j, L w (a+j)=R w (b+j) := by
  intro ν P
  let cut (k : ℕ) (i : Fin 3) (w : Fin 3 → ℕ → Ω) := prefixThenSuffix k (w i,w 2)
  have cutLaw (k : ℕ) (i : Fin 3) (hi : i≠2) : MeasurePreserving (cut k i) P ν := by
    let flat := (MeasurableEquiv.curry (Fin 3) ℕ Ω).symm
    have hflat : MeasurePreserving flat P (Measure.infinitePi fun _ : Fin 3 × ℕ => μ) := by
      refine ⟨flat.measurable,?_⟩
      dsimp only [P,ν]
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.infinitePi_map_curry_symm (fun (_ : Fin 3) (_ : ℕ) => μ)
    let idx (j : ℕ) : Fin 3 × ℕ := if j<k then (i,j) else (2,j-k)
    have inj : Function.Injective idx := by
      intro j l eq
      by_cases jh : j<k <;> by_cases lh : l<k <;> simp [idx,jh,lh,hi] at eq <;> omega
    have sample : MeasurePreserving (fun (w : Fin 3 × ℕ → Ω) j => w (idx j))
        (Measure.infinitePi fun _ : Fin 3 × ℕ => μ) ν :=
      ⟨measurable_pi_lambda _ (fun j => measurable_pi_apply _),Measure.map_infinitePi_infinitePi_of_inj inj⟩
    have eq : (fun (w : Fin 3 × ℕ → Ω) j => w (idx j)) ∘ flat = cut k i := by
      funext w j
      by_cases h : j<k <;> simp [cut,prefixThenSuffix,idx,h,flat]
    rw [← eq]
    exact sample.comp hflat
  have lv := cutLaw a 0 (by decide)
  have rv := cutLaw b 1 (by decide)
  have ind : iIndepFun (fun (i : Fin 3) (w : Fin 3 → ℕ → Ω) => w i) P :=
    iIndepFun_pi (μ:=fun _ : Fin 3 => ν) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  let before (n : ℕ) (w : ℕ → Ω) := fun j : Fin n => w j.val
  have mb (n : ℕ) : Measurable (before n) := measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
  have frozen (k : ℕ) (i : Fin 3) (w : Fin 3 → ℕ → Ω) : before k (cut k i w)=before k (w i) := by
    funext j; simp [before,cut,prefixThenSuffix,j.isLt]
  refine ⟨cut a 0,cut b 1,lv,rv,?_,?_,?_⟩
  · change IndepFun (fun w => before a (cut a 0 w)) (cut b 1) P
    simp only [frozen]
    have h := (ind.indepFun_prodMk (fun i => measurable_pi_apply i) 1 2 0 (by decide) (by decide)).symm.comp
      (mb a) (measurable_prefixThenSuffix b)
    exact h
  · change IndepFun (cut a 0) (fun w => before b (cut b 1 w)) P
    simp only [frozen]
    have h := (ind.indepFun_prodMk (fun i => measurable_pi_apply i) 0 2 1 (by decide) (by decide)).comp
      (measurable_prefixThenSuffix a) (mb b)
    exact h
  · intro w j
    simp [cut,prefixThenSuffix]

end Capacity.Paper62
