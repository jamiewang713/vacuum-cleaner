import Capacity.PoissonModel

/-! Finite exploration estimates derived from the Poisson count laws.

The windows here are deterministic and pairwise disjoint. A branch can depend on the
counts in other windows, but cannot inspect the window whose emptiness it tests.
These results do not yet identify the sigma-algebra of the cleaner's random swept set.
-/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace Capacity

def observedCounts {d n : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (E : Fin n → PoissonWindow d) (I : Finset (Fin n)) (ω : Ω) : I → ℕ :=
  fun i => configurationCount (E i) (config ω)

theorem UnitPoissonCountLaw.observedCounts_aemeasurable {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : Fin n → PoissonWindow d)
    (I : Finset (Fin n)) : AEMeasurable (observedCounts config E I) μ :=
  aemeasurable_pi_lambda _ (fun i => (hProcess.count_law (E i)).aemeasurable)

theorem UnitPoissonCountLaw.count_independent_of_observed {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : Fin n → PoissonWindow d)
    (hE : Pairwise (fun i j => Disjoint (E i).1 (E j).1))
    (j : Fin n) (I : Finset (Fin n)) (hj : j ∉ I) :
    IndepFun (fun ω => configurationCount (E j) (config ω))
      (observedCounts config E I) μ := by
  classical
  have hdisj : Disjoint ({j} : Finset (Fin n)) I := by simpa using hj
  have h := iIndepFun.indepFun_finset₀ {j} I hdisj
    (hProcess.independent_counts n E hE) (fun i => (hProcess.count_law (E i)).aemeasurable)
  change IndepFun (fun ω => configurationCount (E j) (config ω))
    (fun ω (i : I) => configurationCount (E i) (config ω)) μ
  exact h.comp (measurable_pi_apply (⟨j, by simp⟩ : ({j} : Finset (Fin n))))
    (measurable_id : Measurable (fun x : I → ℕ => x))

/-- Exact void probability on any branch determined by finitely many other counts. -/
theorem UnitPoissonCountLaw.void_inter_observation {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : Fin n → PoissonWindow d)
    (hE : Pairwise (fun i j => Disjoint (E i).1 (E j).1))
    (j : Fin n) (I : Finset (Fin n)) (hj : j ∉ I)
    (B : Set (I → ℕ)) (hB : MeasurableSet B) :
    μ ({ω | Disjoint (config ω).1 (E j).1} ∩ (observedCounts config E I ⁻¹' B)) =
      ENNReal.ofReal (Real.exp (-(volume (E j).1).toReal)) *
        μ (observedCounts config E I ⁻¹' B) := by
  have hvoid : {ω | Disjoint (config ω).1 (E j).1} =
      (fun ω => configurationCount (E j) (config ω)) ⁻¹' {0} := by
    ext ω
    exact (configurationCount_eq_zero_iff (E j) (config ω)).symm
  rw [hvoid, (hProcess.count_independent_of_observed E hE j I hj).measure_inter_preimage_eq_mul
    {0} B (measurableSet_singleton 0) hB]
  rw [← hvoid, hProcess.void_probability]

/-- Choosing an uninspected window among disjoint branches costs no union-bound factor. -/
theorem UnitPoissonCountLaw.selected_void_le {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : Fin n → PoissonWindow d)
    (hE : Pairwise (fun i j => Disjoint (E i).1 (E j).1))
    (I : Fin n → Finset (Fin n)) (hI : ∀ j, j ∉ I j)
    (B : ∀ j, Set (I j → ℕ)) (hB : ∀ j, MeasurableSet (B j))
    (hbranches : Pairwise (fun i j => Disjoint
      (observedCounts config E (I i) ⁻¹' B i) (observedCounts config E (I j) ⁻¹' B j)))
    (v : ℝ) (hv : ∀ j, v ≤ (volume (E j).1).toReal) :
    μ (⋃ j, {ω | Disjoint (config ω).1 (E j).1} ∩
      (observedCounts config E (I j) ⁻¹' B j)) ≤ ENNReal.ofReal (Real.exp (-v)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hmass : (∑ j, μ (observedCounts config E (I j) ⁻¹' B j)) ≤ 1 := by
    have h := sum_measure_le_measure_univ (s := Finset.univ)
      (t := fun j => observedCounts config E (I j) ⁻¹' B j)
      (fun j _ => (hProcess.observedCounts_aemeasurable E (I j)).nullMeasurableSet_preimage (hB j))
      (fun i _ j _ hij => (hbranches hij).aedisjoint (μ := μ))
    simpa using h
  calc
    _ ≤ ∑ j, μ ({ω | Disjoint (config ω).1 (E j).1} ∩
        (observedCounts config E (I j) ⁻¹' B j)) := measure_iUnion_fintype_le μ _
    _ = ∑ j, ENNReal.ofReal (Real.exp (-(volume (E j).1).toReal)) *
        μ (observedCounts config E (I j) ⁻¹' B j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hProcess.void_inter_observation E hE j (I j) (hI j) (B j) (hB j)
    _ ≤ ∑ j, ENNReal.ofReal (Real.exp (-v)) *
        μ (observedCounts config E (I j) ⁻¹' B j) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (neg_le_neg (hv j)))) _
    _ = ENNReal.ofReal (Real.exp (-v)) *
        ∑ j, μ (observedCounts config E (I j) ⁻¹' B j) := (Finset.mul_sum ..).symm
    _ ≤ ENNReal.ofReal (Real.exp (-v)) * 1 := mul_le_mul_right hmass _
    _ = _ := mul_one _

end Capacity
