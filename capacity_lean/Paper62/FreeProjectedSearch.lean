import Paper62.FreeExteriorPolicy

/-! Identification of one projected ordinary search, including its entire stopping radius. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical NNReal
namespace Capacity.Paper62
variable {d : ℕ}

def freeQuery (W : Path d) (i : ℕ) : ProtectedQuery d :=
  ⟨W i,nndist (W i) (W (i+1)),some (W (i+1))⟩

def freeProjectedHistory (D : Set (Space d)) (W : Path d) (n : ℕ) : QueryHistory d n :=
  fun i => (freeQuery W i).project D

private theorem ordinary_unused {q : Configuration d} (hi : q.1.Infinite) {start : Space d}
    (hs : start ∉ q.1) (ht : ∀ c ∈ insert start q.1, InjOn (dist c) q.1)
    (y : Space d) (hy : y ∈ q.1) (n : ℕ) :
    let W := greedyPath q.1 start
    (∀ i : Fin n, y ∉ closedBall (W i) (dist (W i) (W (i+1)))) ↔ y ∉ (walkState q.1 start n).2 := by
  intro W
  induction n with
  | zero =>
    have ne : y ≠ start := fun eq => hs (eq ▸ hy)
    simp [walkState,ne]
  | succ n ih =>
    rw [Fin.forall_fin_succ',visited_succ,Finset.mem_insert,not_or]
    have pick := greedyPath_step_spec q.2 hi start n
    have c : W n ∈ insert start q.1 := by
      cases n with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (greedyPath_step_spec q.2 hi start k).1
    change ((∀ i : Fin n, y ∉ closedBall (W i) (dist (W i) (W (i+1)))) ∧
      y ∉ closedBall (W n) (dist (W n) (W (n+1)))) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun eq => h₂ (mem_closedBall.mpr (by rw [eq,dist_comm])),h₁⟩
    · rintro ⟨ne,old⟩
      refine ⟨old,fun h => ne (ht _ c hy pick.1 ?_)⟩
      exact le_antisymm (by simpa only [dist_comm y] using mem_closedBall.mp h) (pick.2.2 _ ⟨hy,old⟩)

theorem free_unseen_configuration (D U : Set (Space d)) {q : Configuration d} (hi : q.1.Infinite)
    {start : Space d} (hs : start ∉ q.1) (ht : ∀ c ∈ insert start q.1, InjOn (dist c) q.1) (n : ℕ) :
    q.1 ∩ unseenRegion U (freeProjectedHistory D (greedyPath q.1 start) n) =
      (q.1 \ ((walkState q.1 start n).2 : Set (Space d))) ∩ U := by
  ext y
  change (y ∈ q.1 ∧ y ∈ U ∧ ∀ i : Fin n, y ∉ closedBall _ _) ↔ _
  by_cases hy : y ∈ q.1
  · rw [show (∀ i : Fin n, y ∉ closedBall ((freeProjectedHistory D _ n i).center) ((freeProjectedHistory D _ n i).radius:ℝ)) ↔ _ from ordinary_unused hi hs ht y hy n]
    simp [hy,and_comm]
  · simp [hy]

/-- The candidate chosen from the genuine exterior minimizes distance among
all remaining exterior points. -/
theorem free_exterior_choice (D : Set (Space d)) (bounded : Bornology.IsBounded D)
    (fallback : Space d) {q : Configuration d} (hi : q.1.Infinite) {start : Space d}
    (hs : start ∉ q.1) (ht : ∀ c ∈ insert start q.1, InjOn (dist c) q.1) (n : ℕ) :
    let W := greedyPath q.1 start
    let h := freeProjectedHistory D W n
    let x := exteriorCandidate D fallback (restrictConfiguration Dᶜ q) h (W n)
    IsGreedyChoice ((q.1 \ ((walkState q.1 start n).2:Set (Space d))) ∩ Dᶜ) (W n) ∅ x := by
  intro W h x
  let rem := (q.1 \ ((walkState q.1 start n).2 : Set (Space d))) ∩ Dᶜ
  let ext := restrictConfiguration (unseenRegion Dᶜ h) (restrictConfiguration Dᶜ q)
  have eq : ext.1 = rem := by
    dsimp only [rem]
    rw [← free_unseen_configuration D Dᶜ hi hs ht n]
    ext y
    change ((y ∈ q.1 ∧ y ∉ D) ∧ y ∈ unseenRegion Dᶜ h) ↔ y ∈ q.1 ∧ y ∈ unseenRegion Dᶜ h
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  obtain ⟨y,hy,hv⟩ := ((q.2.infinite_sdiff_bounded hi bounded).sdiff (walkState q.1 start n).2.finite_toSet).nonempty
  have ne : (ext.1 \ ((∅ : Finset (Space d)) : Set (Space d))).Nonempty :=
    ⟨y,eq.symm ▸ ⟨⟨hy.1,hv⟩,hy.2⟩,by simp⟩
  have choice := nearestUnvisited_isGreedyChoice ext.2 (W n) ∅ ne
  have out : nearestUnvisited ext.1 (W n) ∅ ∉ D := (eq ▸ choice.1.1 : _ ∈ rem).2
  change IsGreedyChoice rem (W n) ∅ (if nearestUnvisited ext.1 (W n) ∅ ∈ D then fallback else _)
  rw [if_neg out,← eq]
  exact choice

theorem free_projected_search (D : Set (Space d)) (bounded : Bornology.IsBounded D) (fallback : Space d)
    {q : Configuration d} (hi : q.1.Infinite) {start : Space d} (hs : start ∉ q.1)
    (ht : ∀ c ∈ insert start q.1, InjOn (dist c) q.1) (n : ℕ) :
    let W := greedyPath q.1 start
    let h := freeProjectedHistory D W n
    let x := exteriorCandidate D fallback (restrictConfiguration Dᶜ q) h (W n)
    let L := nndist (W n) x
    (queryRecord (W n) L (protectedSearch (unseenRegion D h) (W n) L q) = (freeQuery W n).project D) ∧
      (W (n+1) ∉ D → x = W (n+1)) := by
  intro W h x L
  let v := (walkState q.1 start n).2
  have step := greedyPath_step_spec q.2 hi start n
  have xc := free_exterior_choice D bounded fallback hi hs ht n
  change IsGreedyChoice ((q.1 \ (v:Set (Space d))) ∩ Dᶜ) (W n) ∅ x at xc
  have xg := xc.1.1.1
  have pick := step.2.2 x xg
  have c : W n ∈ insert start q.1 := by
    cases n with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (greedyPath_step_spec q.2 hi start k).1
  have inj := ht _ c
  have region := free_unseen_configuration D D hi hs ht n
  have mem (y : Space d) : y ∈ q.1 ∩ unseenRegion D h ↔ y ∈ (q.1 \ (v:Set (Space d))) ∩ D := Set.ext_iff.mp region y
  by_cases hD : W (n+1) ∈ D
  · have valid := (mem _).mpr ⟨⟨step.1,step.2.1⟩,hD⟩
    have good : IsGreedyChoice (q.1 ∩ (unseenRegion D h ∩ closedBall (W n) L)) (W n) ∅ (W (n+1)) := by
      refine ⟨⟨⟨valid.1,valid.2,mem_closedBall.mpr (by rw [dist_comm (W (n+1))]; simpa only [L,coe_nndist] using pick)⟩,by simp⟩,?_⟩
      intro z hz
      have hz' := (mem z).mp ⟨hz.1.1,hz.1.2.1⟩
      exact ⟨step.2.2 z hz'.1,fun eq => (inj step.1 hz.1.1 eq) ▸ le_refl _⟩
    rw [protectedSearch_eq_of_choice good]
    exact ⟨by simp [freeQuery,ProtectedQuery.project,queryRecord,hD],fun neg => (neg hD).elim⟩
  · have best := (xc.2 (W (n+1)) ⟨⟨⟨step.1,step.2.1⟩,hD⟩,by simp⟩).1
    have win : x = W (n+1) := inj xg.1 step.1 (le_antisymm best pick)
    have miss : protectedSearch (unseenRegion D h) (W n) L q = .inr () := by
      apply (protectedSearch_none_iff ..).mpr
      apply Set.disjoint_left.mpr
      intro y hy hy'
      have yy := (mem y).mp ⟨hy,hy'.1⟩
      have close := mem_closedBall.mp hy'.2
      change dist y (W n) ≤ dist (W n) x at close
      rw [win,dist_comm y] at close
      have same : y = W (n+1) := inj hy step.1 (le_antisymm close (step.2.2 y yy.1))
      exact hD (same ▸ yy.2)
    rw [miss]
    exact ⟨by simp [freeQuery,ProtectedQuery.project,queryRecord,hD,L,win],fun _ => win⟩

end Capacity.Paper62
