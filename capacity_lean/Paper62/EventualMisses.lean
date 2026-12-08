import Paper62.ChildCoreVisits

/-! Two facts about the infinite observation records in Proposition 7.2. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical
namespace Capacity.Paper62

variable {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {cfg : Ω → Configuration d} {D : Set (Space d)}

/-- A bounded region contains finitely many atoms, each discovered at most once.
There is no deterministic bound here on the last successful query. -/
theorem ProtectedPolicy.eventually_misses (π : ProtectedPolicy d D E) (hb : Bornology.IsBounded D)
    (e : E) (q : Configuration d) :
    ∃ n : ℕ, ∀ k ≥ n, (π.queryTrace e q k).discovery = none := by
  let tr := π.queryTrace e q
  let S := {i | (tr i).discovery ≠ none}
  let f (i : ℕ) := (tr i).discovery.getD 0
  have hit (i : ℕ) (hi : i ∈ S) : (tr i).discovery = some (f i) := by
    change (tr i).discovery ≠ none at hi
    cases h : (tr i).discovery with
    | none => exact (hi h).elim
    | some w => simp [f,h]
  have spec (i : ℕ) (hi : i ∈ S) : f i ∈ D ∧ dist (tr i).center (f i) = (tr i).radius := by
    have ok : (tr i).Feasible D := π.observe_feasible i e (π.history e q i) q
    simpa only [ProtectedQuery.Feasible,hit i hi] using ok
  have distinct (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) : f i ≠ f j := by
    intro eq
    apply (π.discovery_fresh e q j (hit j hj)).2 i lt
    change dist (f j) (tr i).center ≤ (tr i).radius
    rw [← eq,dist_comm,(spec i hi).2]
  have inj : InjOn f S := by
    intro i hi j hj eq
    exact le_antisymm (le_of_not_gt fun lt => distinct j i hj hi lt eq.symm)
      (le_of_not_gt fun lt => distinct i j hi hj lt eq)
  obtain ⟨r,hr⟩ := hb.subset_closedBall (0 : Space d)
  have fin : (f '' S).Finite := (q.2 0 r).subset (by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨(π.discovery_fresh e q i (hit i hi)).1, hr (spec i hi).1⟩)
  obtain ⟨n,hn⟩ := (fin.of_finite_image inj).bddAbove
  exact ⟨n+1,fun k hk => Classical.byContradiction fun h => (Nat.not_le_of_lt hk) (hn (show k ∈ S from h))⟩

/-- Joint avoidance by a fresh Poisson cloud factors over disjoint regions. -/
theorem protected_void_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : UnitPoissonCountLaw μ cfg) (U : ι → Set (Space d)) (m : ∀ i, MeasurableSet (U i))
    (b : ∀ i, Bornology.IsBounded (U i)) (dj : (univ : Set ι).PairwiseDisjoint U) :
    μ.real {w | Disjoint (cfg w).1 (⋃ i, U i)} = ∏ i, μ.real {w | Disjoint (cfg w).1 (U i)} := by
  have void (A : Set (Space d)) (ma : MeasurableSet A) (ba : Bornology.IsBounded A) :
      μ.real {w | Disjoint (cfg w).1 A} = Real.exp (-volume.real A) := by
    exact (congrArg ENNReal.toReal (hp.void_probability ⟨A,ma,ba⟩)).trans
      (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  have bu : Bornology.IsBounded (⋃ i, U i) := by
    simpa using (show Bornology.IsBounded (⋃ i ∈ (Finset.univ : Finset ι), U i) from (Bornology.isBounded_biUnion_finset _).mpr fun i _ => b i)
  have add := measureReal_biUnion_finset (μ := (volume : Measure (Space d))) (s := Finset.univ)
    (f := U) (by simpa using dj) (fun i _ => m i) (fun i _ => (b i).measure_lt_top.ne)
  simp only [Finset.mem_univ,iUnion_true] at add
  rw [void _ (MeasurableSet.iUnion m) bu,add,← Finset.sum_neg_distrib,Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => (void _ (m i) (b i)).symm

end Capacity.Paper62
