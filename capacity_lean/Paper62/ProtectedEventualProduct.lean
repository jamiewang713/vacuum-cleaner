import Paper62.ProtectedFiniteProduct

/-! The finite-witness conclusion of Proposition 3.1 on the actual
global and local policy spaces. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace Capacity.Paper62

def localEventualSupremum {d : ℕ} {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (μ : Measure Ω) (cfg : Ω → Configuration d) (D : Set (Space d)) (η : Measure F)
    (A : (n : ℕ) → Set (QueryHistory d n)) : ℝ :=
  sSup (range fun τ : ProtectedPolicy d D F =>
    (η.prod μ).real (⋃ n, {p : F × Ω | τ.history p.1 (cfg p.2) n ∈ A n}))

/-- For increasing finite witnesses, the upper bound uses the
single-region suprema of the actual eventual probabilities. -/
theorem protected_eventual_query_product {d : ℕ} {Ω E F ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (D : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i)) (hb : ∀ i, Bornology.IsBounded (D i))
    (hdj : (univ : Set ι).PairwiseDisjoint D) (π : ProtectedPolicy d (⋃ i ∈ (Finset.univ : Finset ι), D i) E)
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Measure F) [IsProbabilityMeasure η]
    (A : ι → (n : ℕ) → Set (QueryHistory d n)) (mA : ∀ i n, MeasurableSet (A i n))
    (hm : ∀ i, Monotone (fun n => {p : E × Ω | projectedHistory (D i) (π.history p.1 (cfg p.2) n) ∈ A i n})) :
    (ν.prod μ).real (⋂ i, ⋃ n, {p : E × Ω | projectedHistory (D i) (π.history p.1 (cfg p.2) n) ∈ A i n}) ≤
      ∏ i, localEventualSupremum μ cfg (D i) η (A i) := by
  let := hp.isProbabilityMeasure
  let M := ν.prod μ
  let J (i : ι) (n : ℕ) := {p : E × Ω | projectedHistory (D i) (π.history p.1 (cfg p.2) n) ∈ A i n}
  let q (i : ι) := localEventualSupremum μ cfg (D i) η (A i)
  have ne (i : ι) : Nonempty (ProtectedPolicy d (D i) F) :=
    exists_protectedPolicy (exterior_nonempty_of_bounded hd (hb i))
  have bound (i : ι) (τ : ProtectedPolicy d (D i) F) :
      (η.prod μ).real (⋃ n, {p : F × Ω | τ.history p.1 (cfg p.2) n ∈ A i n}) ≤ q i :=
    le_csSup (show BddAbove (range fun σ : ProtectedPolicy d (D i) F =>
        (η.prod μ).real (⋃ n, {p : F × Ω | σ.history p.1 (cfg p.2) n ∈ A i n})) from
      ⟨1,by rintro _ ⟨σ,rfl⟩; exact measureReal_le_one⟩) (mem_range_self τ)
  have qn (i : ι) : 0 ≤ q i := measureReal_nonneg.trans (bound i (ne i).some)
  have finiteBound (i : ι) (n : ℕ) : localEventSupremum μ cfg (D i) η (A i n) ≤ q i := by
    let _ := ne i
    apply csSup_le (range_nonempty _)
    rintro _ ⟨σ,rfl⟩
    exact (measureReal_mono (subset_iUnion _ n)).trans (bound i σ)
  have fn (i : ι) (n : ℕ) : 0 ≤ localEventSupremum μ cfg (D i) η (A i n) :=
    measureReal_nonneg.trans (le_csSup (show BddAbove (range fun σ : ProtectedPolicy d (D i) F =>
      (η.prod μ).real {p : F × Ω | σ.history p.1 (cfg p.2) n ∈ A i n}) from
      ⟨1,by rintro _ ⟨σ,rfl⟩; exact measureReal_le_one⟩) (mem_range_self (ne i).some))
  have step (n : ℕ) : M.real (⋂ i, J i n) ≤ ∏ i, q i := by
    have h := protected_finite_query_product hp hc hd Finset.univ D hD hb (by simpa using hdj) π ν η n
      (fun i => A i n) (fun i => mA i n)
    have he : (⋂ i, J i n) = {p : E × Ω | ∀ i, projectedHistory (D i) (π.history p.1 (cfg p.2) n) ∈ A i n} := by
      ext p; simp [J]
    rw [he]
    apply le_trans _ (Finset.prod_le_prod (fun i _ => fn i n) (fun i _ => finiteBound i n))
    simpa only [Finset.mem_univ,true_implies] using h
  have ep : ENNReal.ofReal (∏ i, q i) = ∏ i, ENNReal.ofReal (q i) :=
    ENNReal.ofReal_prod_of_nonneg (fun i _ => qn i)
  apply ENNReal.toReal_le_of_le_ofReal (Finset.prod_nonneg fun i _ => qn i)
  rw [ep]
  apply protected_product_finite_witnesses M J hm
  intro n
  rw [← ep,← ENNReal.ofReal_toReal (measure_ne_top M (⋂ i, J i n))]
  exact ENNReal.ofReal_le_ofReal (step n)

end Capacity.Paper62
