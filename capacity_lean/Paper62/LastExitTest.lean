import Paper62.LastExitCut

/-! The route used in Section 4.2 and its pathwise decomposition
according to the last visit to the fixed history. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62
variable {d : ℕ}

def lastExitRoute (D U Q A : Set (Space d)) (T m H : ℕ) := {v : Path d |
  v 0 ∈ A ∧ (∀ i ≤ T, v i ∈ Q) ∧ (∀ i ∈ Ioc T (T+H), v i ∉ A) ∧
  (∀ i ∈ Icc m (T+H), v i ∉ Q) ∧ (∀ i ∈ Icc (H/2) (T+H), v i ∈ U) ∧
  v ∈ capacityEscapeEvent D univ ∅ ∅ 0 (T+H)}

theorem measurableSet_lastExitRoute (D : Set (Space d)) {U Q A : Set (Space d)}
    (mU : MeasurableSet U) (mQ : MeasurableSet Q) (mA : MeasurableSet A) (T m H : ℕ) :
    MeasurableSet (lastExitRoute D U Q A T m H) := by
  unfold lastExitRoute
  simp only [ofPred_and,ofPred_forall]
  apply (mA.preimage (measurable_pi_apply 0)).inter
  apply (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => mQ.preimage (measurable_pi_apply i)).inter
  apply (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => mA.compl.preimage (measurable_pi_apply i)).inter
  apply (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => mQ.compl.preimage (measurable_pi_apply i)).inter
  apply (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => mU.preimage (measurable_pi_apply i)).inter
  exact measurableSet_capacityEscapeEvent D MeasurableSet.univ MeasurableSet.empty MeasurableSet.empty 0 (T+H)

theorem lastExitRoute_cover (D U Q A : Set (Space d)) (T m H : ℕ) (L : ℝ) :
    lastExitRoute D U Q A T m H ⊆ {v | ∃ t ≤ T, L < cutOverlap v t (T+H)} ∪
      ⋃ t ∈ Finset.range (T+1), lastCutEvent (A ∩ Q) (capacityEscapeEvent D U Q A m H) t H L := by
  rintro v ⟨h₀,hQ,hA,avoid,spend,inside⟩
  by_cases bad : ∃ t ≤ T, L < cutOverlap v t (T+H)
  · exact Or.inl bad
  let I := (Finset.range (T+1)).filter fun i => v i ∈ A
  have non : I.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h₀⟩⟩
  let t := I.max' non
  have ht := Finset.mem_filter.mp (I.max'_mem non)
  have htT : t ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp ht.1)
  have last (j : ℕ) (hj : t < j) (hS : j ≤ T+H) : v j ∉ A := by
    by_cases h : j ≤ T
    · exact fun hv => hj.not_ge (Finset.le_max' I j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hv⟩))
    · exact hA j ⟨by omega,hS⟩
  apply Or.inr
  refine mem_iUnion₂.mpr ⟨t,ht.1,⟨ht.2,hQ t htT⟩,?_,?_⟩
  · refine ⟨fun i hi => ⟨last _ (by omega) (by omega),?_⟩,fun i hi => avoid _ ⟨by have := hi.1; omega,by have := hi.2; omega⟩,
      fun i hi => spend _ ⟨by have := hi.1; omega,by have := hi.2; omega⟩⟩
    exact (inside.1 (t+i) (by omega)).2
  · exact (cutOverlap_mono v t (Nat.add_le_add_right htT H)).trans (le_of_not_gt fun h => bad ⟨t,htT,h⟩)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}

/-- Restricted volume of starting points gives a time-t endpoint
measure dominated by volume, for every nonnegative measurable test. -/
theorem integrated_tip_le (hp : UnitPoissonCountLaw μ cfg) (E : Set (Space d)) (t : ℕ)
    {f : Space d → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x in E, ∫⁻ v, f (v t) ∂poissonGreedyLaw μ cfg x) ≤ ∫⁻ z, f z := by
  let ν := poissonGreedyLaw μ cfg 0
  let := hp.greedyLaw_isProbabilityMeasure 0
  have eq (x : Space d) : (∫⁻ v, f (v t) ∂poissonGreedyLaw μ cfg x) = ∫⁻ v, f (x+v t) ∂ν := by
    have shift : Measurable (fun (v : Path d) (n : ℕ) => x+v n) :=
      measurable_pi_lambda _ fun i => measurable_const.add (measurable_pi_apply i)
    rw [congrFun hp.poissonGreedyLaw_eq_translatedFreshLaw x,translatedFreshLaw]
    exact lintegral_map (μ := ν) (mf.comp (measurable_pi_apply t)) shift
  simp_rw [eq]
  apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans
  have ms : Measurable (fun p : Space d × Path d => f (p.1+p.2 t)) :=
    mf.comp (measurable_fst.add ((measurable_pi_apply t).comp measurable_snd))
  rw [lintegral_lintegral_swap ms.aemeasurable]
  simp only [lintegral_add_right_eq_self f,lintegral_const,measure_univ,mul_one,le_refl]

end Capacity.Paper62
