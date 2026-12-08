import Paper62.ChildDomainPartition
import Paper62.ChildWindowWitness

/-! The bad-child product estimate in Proposition 7.1, for the original parent
controller and the child records on the parent's completed-query clock. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

private theorem witness_mono (o : Space d) (r s₀ δ : ℝ) {L : ℕ} (pos : 0<L) (tr : ℕ → ProtectedQuery d)
    {n m : ℕ} (le : n≤m) (h : (fun i : Fin n => tr i)∈failedChildWitness o r s₀ δ L n) :
    (fun i : Fin m => tr i)∈failedChildWitness o r s₀ δ L m := by
  obtain ⟨u,stop,test⟩ := (failedChildWitness_iff o r s₀ δ pos n tr).mp h
  exact (failedChildWitness_iff o r s₀ δ pos m tr).mpr ⟨u,stop.trans le,test⟩

private theorem witness_eventual (o : Space d) (r s₀ δ : ℝ) {L : ℕ} (pos : 0<L) (tr : ℕ → ProtectedQuery d) :
    (∃ n, (fun i : Fin n => tr i)∈failedChildWitness o r s₀ δ L n) ↔ tr∈failedCoreWindow o r s₀ δ L := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨u,_,test⟩ := (failedChildWitness_iff o r s₀ δ pos n tr).mp h
    exact ⟨u,test⟩
  · rintro ⟨u,test⟩
    exact ⟨u+L,(failedChildWitness_iff o r s₀ δ pos (u+L) tr).mpr ⟨u,le_rfl,test⟩⟩

attribute [local irreducible] ProtectedPolicy.history ProtectedPolicy.queryTrace failedCoreWindow failedChildWitness

set_option maxHeartbeats 800000 in
/-- An arbitrary fixed family of disjoint enlarged children has joint failure
probability at most the product of the single-child H2 bounds. -/
theorem bad_child_product {ι Ω E F : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0<d)
    (o : Space d) (R : ℝ) (b : ι → Space d) (r s₀ δ : ℝ) (L : ℕ) (pos : 0<L)
    (inside : ∀ i, ball (b i) (4*r)⊆ball o (4*R))
    (disjoint : (univ : Set ι).PairwiseDisjoint (fun i => ball (b i) (4*r)))
    (π : ProtectedPolicy d (ball o (4*R)) E) (ν : Measure E) [IsProbabilityMeasure ν]
    (η : Measure F) [IsProbabilityMeasure η] (p : ℝ) (pn : 0≤p)
    (single : ∀ i (τ : ProtectedPolicy d (ball (b i) (4*r)) F),
      (η.prod μ) {z | τ.queryTrace z.1 (cfg z.2)∈failedCoreWindow (b i) r s₀ δ L}≤ENNReal.ofReal p) :
    (ν.prod μ) {z | ∀ i, (fun j => (π.queryTrace z.1 (cfg z.2) j).project (ball (b i) (4*r)))∈
      failedCoreWindow (b i) r s₀ δ L} ≤ ENNReal.ofReal (p^Fintype.card ι) := by
  let := hp.isProbabilityMeasure
  let D := ball o (4*R)
  let C := childPartition D b (4*r)
  let V := ⋃ i∈(Finset.univ : Finset (Option ι)), C i
  obtain ⟨op,bound,dis,sub,meas,null⟩ := child_partition_geometry hd D isOpen_ball isBounded_ball b (4*r) inside disjoint
  let σ : ProtectedPolicy d V E := π.restrictDomain sub
  let A : Option ι → (n : ℕ) → Set (QueryHistory d n)
    | none,_ => univ
    | some i,n => failedChildWitness (b i) r s₀ δ L n
  have mA (i : Option ι) (n : ℕ) : MeasurableSet (A i n) := by
    cases i with
    | none => exact MeasurableSet.univ
    | some i => exact measurableSet_failedChildWitness ..
  have history (i : Option ι) (z : E × Ω) (n : ℕ) :
      projectedHistory (C i) (σ.history z.1 (cfg z.2) n)=
      (fun j : Fin n => (σ.queryTrace z.1 (cfg z.2) j).project (C i)) := by
    funext j; simp only [projectedHistory,ProtectedPolicy.history_apply_trace]
  have mono (i : Option ι) : Monotone (fun n => {z : E × Ω |
      projectedHistory (C i) (σ.history z.1 (cfg z.2) n)∈A i n}) := by
    intro n m nm z h
    cases i with
    | none => exact mem_univ _
    | some i =>
      change projectedHistory (C (some i)) (σ.history z.1 (cfg z.2) n)∈A (some i) n at h
      change projectedHistory (C (some i)) (σ.history z.1 (cfg z.2) m)∈A (some i) m
      rw [history (some i) z n] at h
      rw [history (some i) z m]
      exact witness_mono (b i) r s₀ δ pos (fun j => (σ.queryTrace z.1 (cfg z.2) j).project (C (some i))) nm h
  have product := protected_eventual_query_product hp hc hd C op bound dis σ ν η A mA mono
  let price : Option ι → ℝ := fun i => i.elim 1 (fun _ => p)
  have cap (i : Option ι) : localEventualSupremum μ cfg (C i) η (A i)≤price i := by
    let _ := exists_protectedPolicy (E:=F) (exterior_nonempty_of_bounded hd (bound i))
    apply csSup_le (range_nonempty _)
    rintro _ ⟨τ,rfl⟩
    cases i with
    | none => exact measureReal_le_one
    | some i =>
      have same : (⋃ n, {z : F × Ω | τ.history z.1 (cfg z.2) n∈A (some i) n}) =
          {z | τ.queryTrace z.1 (cfg z.2)∈failedCoreWindow (b i) r s₀ δ L} := by
        ext z
        rw [mem_iUnion]
        change (∃ n, τ.history z.1 (cfg z.2) n∈failedChildWitness (b i) r s₀ δ L n) ↔ _
        simp_rw [show ∀ n, τ.history z.1 (cfg z.2) n=(fun j : Fin n => τ.queryTrace z.1 (cfg z.2) j) from
          fun n => funext (τ.history_apply_trace z.1 (cfg z.2) n)]
        exact witness_eventual (b i) r s₀ δ pos (τ.queryTrace z.1 (cfg z.2))
      change (η.prod μ).real (⋃ n, {z : F × Ω | τ.history z.1 (cfg z.2) n∈A (some i) n})≤p
      rw [same]
      exact ENNReal.toReal_le_of_le_ofReal pn (single i τ)
  have nonneg (i : Option ι) : 0≤localEventualSupremum μ cfg (C i) η (A i) := by
    obtain ⟨τ⟩ := exists_protectedPolicy (E:=F) (exterior_nonempty_of_bounded hd (bound i))
    exact measureReal_nonneg.trans (le_csSup (show BddAbove (range fun τ : ProtectedPolicy d (C i) F =>
      (η.prod μ).real (⋃ n, {z : F × Ω | τ.history z.1 (cfg z.2) n∈A i n})) from
      ⟨1,by rintro _ ⟨τ,rfl⟩; exact measureReal_le_one⟩) (mem_range_self τ))
  have total := product.trans (Finset.prod_le_prod (fun i _ => nonneg i) (fun i _ => cap i))
  rw [Fintype.prod_option] at total
  simp only [price,Option.elim,Finset.prod_const,Finset.card_univ,one_mul] at total
  apply (measure_mono_ae ?_).trans ((ENNReal.ofReal_le_ofReal total).trans_eq' (ENNReal.ofReal_toReal (measure_ne_top _ _)))
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (π.ae_restrictDomain_history hp sub meas null)] with z eq
  intro all
  apply mem_iInter.mpr
  intro i
  cases i with
  | none => exact mem_iUnion.mpr ⟨0,mem_univ _⟩
  | some i =>
    obtain ⟨n,hn⟩ := (witness_eventual (b i) r s₀ δ pos (fun j => (π.queryTrace z.1 (cfg z.2) j).project (C (some i)))).mpr (all i)
    apply mem_iUnion.mpr ⟨n,?_⟩
    change projectedHistory (C (some i)) (σ.history z.1 (cfg z.2) n)∈failedChildWitness (b i) r s₀ δ L n
    rw [show σ.history z.1 (cfg z.2) n=π.history z.1 (cfg z.2) n from eq _ n]
    change (fun j : Fin n => (π.history z.1 (cfg z.2) n j).project (C (some i)))∈failedChildWitness (b i) r s₀ δ L n
    simpa only [ProtectedPolicy.history_apply_trace] using hn

end Capacity.Paper62

