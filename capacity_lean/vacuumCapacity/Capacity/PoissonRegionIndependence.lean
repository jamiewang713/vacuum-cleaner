import Capacity.PoissonLawUniqueness

/-! Independence of the entire configurations in disjoint deterministic regions,
derived from the original finite-window count laws. Windows within either family
may overlap. Completion is used only for the already-proved count measurability. -/

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem UnitPoissonCountLaw.disjoint_countVectors_independent {d : ℕ} {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (E : ι → PoissonWindow d) (G : κ → PoissonWindow d)
    (hE : Pairwise (fun i j => Disjoint (E i).1 (E j).1))
    (hG : Pairwise (fun i j => Disjoint (G i).1 (G j).1))
    (hcross : ∀ i j, Disjoint (E i).1 (G j).1) :
    IndepFun (fun ω i => configurationCount (E i) (config ω))
      (fun ω j => configurationCount (G j) (config ω)) μ := by
  let K : ι ⊕ κ → PoissonWindow d := Sum.elim E G
  have hK : Pairwise (fun i j => Disjoint (K i).1 (K j).1) := by
    intro i j hij
    cases i with
    | inl i =>
        cases j with
        | inl j => exact hE (fun h => hij (congrArg Sum.inl h))
        | inr j => exact hcross i j
    | inr i =>
        cases j with
        | inl j => exact (hcross j i).symm
        | inr j => exact hG (fun h => hij (congrArg Sum.inr h))
  let I : Finset (ι ⊕ κ) := Finset.univ.image Sum.inl
  let J : Finset (ι ⊕ κ) := Finset.univ.image Sum.inr
  have hIJ : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro z hzI hzJ
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hzI
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzJ
    exact Sum.inl_ne_inr (hi.trans hj.symm)
  have hind := iIndepFun.indepFun_finset₀ I J hIJ
    (hProcess.independent_counts_fintype K hK)
    (fun i => (hProcess.count_law (K i)).aemeasurable)
  have hmI : Measurable (fun x : I → ℕ => fun i : ι => x ⟨Sum.inl i, by simp [I]⟩) :=
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hmJ : Measurable (fun x : J → ℕ => fun j : κ => x ⟨Sum.inr j, by simp [J]⟩) :=
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  exact hind.comp hmI hmJ

theorem UnitPoissonCountLaw.countVectors_independent {d : ℕ} {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (E : ι → PoissonWindow d) (G : κ → PoissonWindow d)
    (hcross : ∀ i j, Disjoint (E i).1 (G j).1) :
    IndepFun (fun ω i => configurationCount (E i) (config ω))
      (fun ω j => configurationCount (G j) (config ω)) μ := by
  have hcrossAtoms : ∀ s t, Disjoint (windowAtom E s).1 (windowAtom G t).1 := by
    intro s t
    exact (disjoint_iUnion_left.mpr (fun i => disjoint_iUnion_right.mpr (hcross i))).mono
      (windowAtom_subset_union E s) (windowAtom_subset_union G t)
  have hind := hProcess.disjoint_countVectors_independent (windowAtom E) (windowAtom G)
    (windowAtom_pairwise_disjoint E) (windowAtom_pairwise_disjoint G) hcrossAtoms
  have h := hind.comp (measurable_reconstructWindowCounts (ι := ι))
    (measurable_reconstructWindowCounts (ι := κ))
  have hrecE : reconstructWindowCounts ∘ (fun ω s => configurationCount (windowAtom E s) (config ω)) =
      (fun ω i => configurationCount (E i) (config ω)) := by
    funext ω i
    exact (configurationCount_eq_sum_atoms E i (config ω)).symm
  have hrecG : reconstructWindowCounts ∘ (fun ω s => configurationCount (windowAtom G s) (config ω)) =
      (fun ω j => configurationCount (G j) (config ω)) := by
    funext ω j
    exact (configurationCount_eq_sum_atoms G j (config ω)).symm
  simpa only [hrecE, hrecG] using h

theorem iSup_finset_countInformation {d : ℕ} {Ω ι : Type*}
    (config : Ω → Configuration d) (E : ι → PoissonWindow d) :
    (⨆ s : Finset ι, ⨆ i : s, countInformation config (E i.1)) =
      ⨆ i, countInformation config (E i) := by
  apply le_antisymm
  · exact iSup_le (fun s => iSup_le (fun i =>
      le_iSup (fun j : ι => countInformation config (E j)) i.1))
  · refine iSup_le (fun i => ?_)
    exact le_iSup_of_le {i} (le_iSup_of_le (⟨i, by simp⟩ : ({i} : Finset ι)) le_rfl)

theorem UnitPoissonCountLaw.countFamilies_independent {d : ℕ} {Ω ι κ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : ι → PoissonWindow d)
    (G : κ → PoissonWindow d) (hcross : ∀ i j, Disjoint (E i).1 (G j).1) :
    Indep (⨆ i, countInformation config (E i)) (⨆ j, countInformation config (G j)) μ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hzero : @IsZeroOrProbabilityMeasure Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) μ.completion :=
    ⟨Or.inr (show μ (univ : Set Ω) = 1 from measure_univ)⟩
  let mE : Finset ι → MeasurableSpace Ω := fun s => ⨆ i : s, countInformation config (E i.1)
  let mG : Finset κ → MeasurableSpace Ω := fun s => ⨆ i : s, countInformation config (G i.1)
  have hleE (s : Finset ι) : mE s ≤
      inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ)) :=
    iSup_le (fun i => hProcess.countInformation_le_completion (E i.1))
  have hleG (s : Finset κ) : mG s ≤
      inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ)) :=
    iSup_le (fun i => hProcess.countInformation_le_completion (G i.1))
  have hmonoE : Monotone mE := by
    intro s t hst
    exact iSup_le (fun i => le_iSup_of_le (⟨i.1, hst i.2⟩ : t) le_rfl)
  have hmonoG : Monotone mG := by
    intro s t hst
    exact iSup_le (fun i => le_iSup_of_le (⟨i.1, hst i.2⟩ : t) le_rfl)
  have hfinite (s : Finset ι) (t : Finset κ) : @Indep Ω (mE s) (mG t)
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) μ.completion := by
    apply (indep_completion_iff _ _).mpr
    change Indep (⨆ i : s, MeasurableSpace.comap
      (fun ω => configurationCount (E i.1) (config ω)) inferInstance)
      (⨆ j : t, MeasurableSpace.comap
        (fun ω => configurationCount (G j.1) (config ω)) inferInstance) μ
    rw [← MeasurableSpace.comap_process_pi, ← MeasurableSpace.comap_process_pi]
    exact hProcess.countVectors_independent (fun i : s => E i.1) (fun j : t => G j.1)
      (fun i j => hcross i.1 j.1)
  have hright (s : Finset ι) : @Indep Ω (⨆ t, mG t) (mE s)
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) μ.completion :=
    @indep_iSup_of_monotone Ω (Finset κ) mG (mE s)
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) μ.completion inferInstance hzero
      (fun t => (hfinite s t).symm) hleG (hleE s) hmonoG
  have h := @indep_iSup_of_monotone Ω (Finset ι) mE (⨆ t, mG t)
    (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) μ.completion
    inferInstance hzero (fun s => (hright s).symm) hleE (iSup_le hleG) hmonoE
  have h' := (indep_completion_iff _ _).mp h
  simpa only [mE, mG, iSup_finset_countInformation] using h'

theorem UnitPoissonCountLaw.restricted_configurations_independent {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) {A B : Set (Space d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : Disjoint A B) :
    IndepFun (fun ω => restrictConfiguration A (config ω))
      (fun ω => restrictConfiguration B (config ω)) μ := by
  change Indep (MeasurableSpace.comap (fun ω => restrictConfiguration A (config ω)) inferInstance)
    (MeasurableSpace.comap (fun ω => restrictConfiguration B (config ω)) inferInstance) μ
  rw [restricted_configuration_information config A hA, restricted_configuration_information config B hB]
  exact hProcess.countFamilies_independent (windowIntersection A hA) (windowIntersection B hB)
    (fun E G => hdisj.mono inter_subset_right inter_subset_right)

theorem UnitPoissonCountLaw.inside_inter_exterior_configuration {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) {A : Set (Space d)} (hA : MeasurableSet A)
    (C B : Set (Configuration d)) (hC : MeasurableSet C) (hB : MeasurableSet B) :
    μ ({ω | restrictConfiguration A (config ω) ∈ C} ∩
      {ω | restrictConfiguration Aᶜ (config ω) ∈ B}) =
      μ {ω | restrictConfiguration A (config ω) ∈ C} *
        μ {ω | restrictConfiguration Aᶜ (config ω) ∈ B} :=
  (hProcess.restricted_configurations_independent hA hA.compl disjoint_compl_right).measure_inter_preimage_eq_mul
    C B hC hB

end Capacity
