import Paper62.MonitorSweep

/-! The pathwise common stop of all monitors through a finite query truncation. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62.ProtectedPolicy
variable {d : ℕ} {D : Set (Space d)} {E ι : Type*} [MeasurableSpace E]

def partialMonitorMass (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (n : ℕ) (r : ℝ) (Q : Set (Space d)) : ℝ :=
  volume.real (cthickening 1 (π.partialHistory e q n r) ∩ Q) + π.partialCount e q n r Q

/-- A discovery becomes the next center. A restart outside the domain adds
no unit-thickened volume inside a monitor with unit clearance. -/
theorem monitor_query_transition (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (n : ℕ) (Q : Set (Space d)) (clear : ∀ x ∈ Q, closedBall x 1 ⊆ D) :
    let tr := π.queryTrace e q
    cthickening 1 (π.partialHistory e q (n+1) 0) ∩ Q =
      cthickening 1 (π.partialHistory e q n (tr n).radius) ∩ Q := by
  intro tr
  let c := (tr (n+1)).center
  let F := π.partialHistory e q n (tr n).radius
  have completed : completedSweep D (π.history e q (n+1)) = F :=
    completedSweep_snoc D (π.history e q n) (tr n)
  change cthickening 1 (completedSweep D (π.history e q (n+1)) ∪ (closure D ∩ closedBall c 0)) ∩ Q = _
  rw [completed,monitor_clipped_thickening _ _ _ _ (by norm_num) (fun x hx => (clear x hx).trans subset_closure),add_zero]
  have next : (tr n).NextCenter D c := by
    change (π.queryTrace e q n).NextCenter D (π.queryTrace e q (n+1)).center
    rw [π.queryTrace_center]
    simpa only [queryTrace,history,Fin.snoc_last] using π.next_center n (e,π.history e q (n+1))
  have feasible : (tr n).Feasible D := π.observe_feasible n e (π.history e q n) q
  apply Subset.antisymm _ (inter_subset_inter_left _ subset_union_left)
  rintro x ⟨h|h,hq⟩
  · exact ⟨h,hq⟩
  · have hcD := clear x hq (mem_closedBall.mpr (dist_comm x c ▸ mem_closedBall.mp h))
    cases he : (tr n).discovery with
    | none =>
      simp only [ProtectedQuery.NextCenter,he] at next
      exact (next hcD).elim
    | some w =>
      simp only [ProtectedQuery.NextCenter,he] at next
      change c = w at next
      simp only [ProtectedQuery.Feasible,he] at feasible
      have hcF : c ∈ F := Or.inr ⟨subset_closure hcD,mem_closedBall.mpr (by rw [next, dist_comm,feasible.2])⟩
      exact ⟨closedBall_subset_cthickening hcF 1 h,hq⟩

private theorem initial_monitor_volume (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (Q : Set (Space d)) (clear : ∀ x ∈ Q, closedBall x 1 ⊆ D) :
    volume.real (cthickening 1 (π.partialHistory e q 0 0) ∩ Q) ≤ volume.real (closedBall (0 : Space d) 1) := by
  let c := (π.queryTrace e q 0).center
  change volume.real (cthickening 1 (completedSweep D (π.history e q 0) ∪ (closure D ∩ closedBall c 0)) ∩ Q) ≤ _
  rw [monitor_clipped_thickening _ _ _ _ (by norm_num) (fun x hx => (clear x hx).trans subset_closure),add_zero]
  simp only [completedSweep,iUnion_of_empty,cthickening_empty,empty_union]
  calc
    _ ≤ volume.real (closedBall c 1) := measureReal_mono inter_subset_left measure_closedBall_lt_top.ne
    _ = _ := by rw [Measure.real,Measure.addHaar_closedBall_center volume]; rfl

/-- Through the last permitted query (including a spend query), stop at the
first mass threshold in the whole family or at the truncation. All earlier
queries and earlier radii in the selected query are strictly below threshold. -/
theorem common_monitor_stop (hd : 0 < d) (π : ProtectedPolicy d D E) (e : E)
    (q : Configuration d) (N : ℕ) (I : Finset ι) (z : ι → Space d) (ρ H : ι → ℝ)
    (clear : ∀ i ∈ I, ∀ x ∈ ball (z i) (ρ i), closedBall x 1 ⊆ D)
    (init : ∀ i ∈ I, volume.real (closedBall (0 : Space d) 1) ≤ H i) :
    let L := fun k => ((π.queryTrace e q k).radius:ℝ)
    let M := fun k r i => π.partialMonitorMass e q k r (ball (z i) (ρ i))
    ∃ n ≤ N, ∃ l ∈ Icc 0 (L n),
      (∀ k < n, ∀ t ∈ Icc 0 (L k), ∀ i ∈ I, M k t i < H i) ∧
      (∀ t ∈ Ico 0 l, ∀ i ∈ I, M n t i < H i) ∧
      (∀ i ∈ I, M n l i ≤ H i+1) ∧
      ((n = N ∧ l = L n) ∨ ∃ i ∈ I, H i ≤ M n l i) := by
  intro L M
  let P (k : ℕ) := k = N ∨ ∃ t ∈ Icc 0 (L k), ∃ i ∈ I, H i ≤ M k t i
  have existsP : ∃ k, P k := ⟨N,Or.inl rfl⟩
  let n := Nat.find existsP
  have hn : P n := Nat.find_spec existsP
  have maxN : n ≤ N := Nat.find_min' existsP (Or.inl rfl)
  have prior (k) (hk : k < n) (t) (ht : t ∈ Icc 0 (L k)) (i) (hi : i ∈ I) : M k t i < H i := by
    by_contra! h
    exact Nat.find_min existsP hk (Or.inr ⟨t,ht,i,hi,h⟩)
  have start (i) (hi : i ∈ I) :
      volume.real (cthickening 1 (π.partialHistory e q n 0) ∩ ball (z i) (ρ i)) +
        protectedCount (π.queryTrace e q) n (ball (z i) (ρ i)) ≤ H i := by
    cases hn' : n with
    | zero =>
      simpa only [protectedCount,Finset.range_zero,Finset.filter_empty,Finset.card_empty,Nat.cast_zero,add_zero]
        using (π.initial_monitor_volume e q _ (clear i hi)).trans (init i hi)
    | succ k =>
      rw [π.monitor_query_transition e q k _ (clear i hi)]
      have h := prior k (by omega) (L k) ⟨(π.queryTrace e q k).radius.coe_nonneg,le_rfl⟩ i hi
      simpa only [M,partialMonitorMass,partialCount,L,ite_true,eq_self] using h.le
  obtain ⟨l,range,before,bound,last⟩ := π.first_monitor_radius hd e q n I z ρ H
    (fun i hi x hx => (clear i hi x hx).trans subset_closure) start
  refine ⟨n,maxN,l,range,prior,before,bound,?_⟩
  rcases last with he|hit
  · rcases hn with heN|⟨t,ht,i,hi,reached⟩
    · exact Or.inl ⟨heN,he⟩
    · rcases ht.2.eq_or_lt with eq|lt
      · exact Or.inr ⟨i,hi,by simpa only [eq,he] using reached⟩
      · exact ((before t ⟨ht.1,he.symm ▸ lt⟩ i hi).not_ge reached).elim
  · exact Or.inr hit

end Capacity.Paper62.ProtectedPolicy
