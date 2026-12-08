import Capacity.PoissonWindowPartition

/-! A window's count is independent of finitely many counts outside that window.
The outside windows may overlap each other: independence is derived by refining them,
not added to the Poisson model specification. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace Capacity

theorem UnitPoissonCountLaw.independent_counts_fintype {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : ι → PoissonWindow d)
    (hE : Pairwise (fun i j => Disjoint (E i).1 (E j).1)) :
    iIndepFun (fun i ω => configurationCount (E i) (config ω)) μ := by
  classical
  let e := Fintype.equivFin ι
  have h := hProcess.independent_counts (Fintype.card ι) (fun j => E (e.symm j))
    (fun _ _ hij => hE (fun heq => hij (e.symm.injective heq)))
  simpa using iIndepFun.precomp e.injective h

theorem UnitPoissonCountLaw.count_independent_of_disjoint_vector {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (F : PoissonWindow d)
    (E : ι → PoissonWindow d) (hF : ∀ i, Disjoint F.1 (E i).1)
    (hE : Pairwise (fun i j => Disjoint (E i).1 (E j).1)) :
    IndepFun (fun ω => configurationCount F (config ω))
      (fun ω i => configurationCount (E i) (config ω)) μ := by
  classical
  let G : Option ι → PoissonWindow d := fun i => i.elim F E
  have hG : Pairwise (fun i j => Disjoint (G i).1 (G j).1) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact hF j
    | some i =>
      cases j with
      | none => exact (hF i).symm
      | some j => exact hE (fun h => hij (congrArg some h))
  let I : Finset (Option ι) := Finset.univ.erase none
  have hdisj : Disjoint ({none} : Finset (Option ι)) I := by simp [I]
  have hind := iIndepFun.indepFun_finset₀ {none} I hdisj
    (hProcess.independent_counts_fintype G hG) (fun i => (hProcess.count_law (G i)).aemeasurable)
  have hmeas : Measurable (fun x : I → ℕ => fun i : ι =>
      x ⟨some i, by simp [I]⟩) := by
    exact measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  exact hind.comp (measurable_pi_apply (⟨none, by simp⟩ : ({none} : Finset (Option ι)))) hmeas

theorem UnitPoissonCountLaw.count_independent_of_outside_vector {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (F : PoissonWindow d)
    (E : ι → PoissonWindow d) (hF : ∀ i, Disjoint F.1 (E i).1) :
    IndepFun (fun ω => configurationCount F (config ω))
      (fun ω i => configurationCount (E i) (config ω)) μ := by
  classical
  have hatoms : ∀ s, Disjoint F.1 (windowAtom E s).1 := by
    intro s
    exact (disjoint_iUnion_right.mpr hF).mono_right (windowAtom_subset_union E s)
  have hind := hProcess.count_independent_of_disjoint_vector F (windowAtom E)
    hatoms (windowAtom_pairwise_disjoint E)
  let reconstruct : (Finset ι → ℕ) → (ι → ℕ) := fun x i =>
    ∑ s : Finset ι, if i ∈ s then x s else 0
  have hmeas : Measurable reconstruct := by
    dsimp [reconstruct]
    fun_prop
  have h := hind.comp measurable_id hmeas
  have heq : reconstruct ∘ (fun ω s => configurationCount (windowAtom E s) (config ω)) =
      (fun ω i => configurationCount (E i) (config ω)) := by
    funext ω i
    exact (configurationCount_eq_sum_atoms E i (config ω)).symm
  simpa only [Function.id_comp, heq] using h

theorem UnitPoissonCountLaw.void_inter_outside_counts {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (F : PoissonWindow d)
    (E : ι → PoissonWindow d) (hF : ∀ i, Disjoint F.1 (E i).1)
    (B : Set (ι → ℕ)) (hB : MeasurableSet B) :
    μ ({ω | Disjoint (config ω).1 F.1} ∩
      (fun ω i => configurationCount (E i) (config ω)) ⁻¹' B) =
      ENNReal.ofReal (Real.exp (-(volume F.1).toReal)) *
        μ ((fun ω i => configurationCount (E i) (config ω)) ⁻¹' B) := by
  have hvoid : {ω | Disjoint (config ω).1 F.1} =
      (fun ω => configurationCount F (config ω)) ⁻¹' {0} := by
    ext ω
    exact (configurationCount_eq_zero_iff F (config ω)).symm
  rw [hvoid, (hProcess.count_independent_of_outside_vector F E hF).measure_inter_preimage_eq_mul
    {0} B (measurableSet_singleton 0) hB]
  rw [← hvoid, hProcess.void_probability]

end Capacity
