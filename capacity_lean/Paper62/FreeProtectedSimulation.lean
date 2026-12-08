import Paper62.FreeProjectedSearch

/-! Agreement of the entire ordinary exploration with the protected
controller driven by its own exterior. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {D : Set (Space d)}

theorem free_projected_history (mD : MeasurableSet D) (bounded : Bornology.IsBounded D)
    (start fallback : Space d) (hf : fallback ∉ D) {q : Configuration d} (hi : q.1.Infinite)
    (hs : start ∉ q.1) (ht : ∀ c ∈ insert start q.1, InjOn (dist c) q.1) (n : ℕ) :
    let π := freeExteriorPolicy mD start fallback hf
    let ext := restrictConfiguration Dᶜ q
    let W := greedyPath q.1 start
    π.history ext q n = freeProjectedHistory D W n ∧ (π.action n (ext,π.history ext q n)).1 = W n := by
  intro π ext W
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _,rfl⟩
  | succ n ih =>
    let h := freeProjectedHistory D W n
    let x := exteriorCandidate D fallback ext h (W n)
    obtain ⟨proj,win⟩ := free_projected_search D bounded fallback hi hs ht n
    have cen : freeQueryCenter D start fallback ext n (π.history ext q n) = W n := ih.2
    have recd : π.observe n ext (π.history ext q n) q = (freeQuery W n).project D := by
      let c := freeQueryCenter D start fallback ext n (π.history ext q n)
      let L := nndist c (exteriorCandidate D fallback ext (π.history ext q n) c)
      change queryRecord c L (protectedSearch (unseenRegion D (π.history ext q n)) c L q) = _
      dsimp only [L,c]; rw [cen,ih.1]
      exact proj
    have eq : π.history ext q (n+1) = freeProjectedHistory D W (n+1) := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [ProtectedPolicy.history,Fin.snoc_last,freeProjectedHistory,Fin.val_last] using recd
      · simpa only [ProtectedPolicy.history,Fin.snoc_castSucc,freeProjectedHistory,Fin.val_castSucc] using congrFun ih.1 k
    refine ⟨eq,?_⟩
    rw [eq]
    change ((freeQuery W n).project D).outcome.elim id (fun _ => x) = W (n+1)
    by_cases inside : W (n+1) ∈ D
    · simp [ProtectedQuery.project,freeQuery,ProtectedQuery.outcome,inside]
    · simpa [ProtectedQuery.project,freeQuery,ProtectedQuery.outcome,inside] using win inside

theorem free_projected_trace_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d) (mD : MeasurableSet D) (bounded : Bornology.IsBounded D)
    (start fallback : Space d) (hf : fallback ∉ D) :
    ∀ᵐ z ∂μ, ∀ n, (freeExteriorPolicy mD start fallback hf).queryTrace (restrictConfiguration Dᶜ (cfg z)) (cfg z) n =
      (freeQuery (greedyPath (cfg z).1 start) n).project D := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  filter_upwards [hp.ae_infinite hd,hp.radial_injective_ae hd start,
    hp.disjoint_null_set_ae (measurableSet_singleton start) (measure_singleton start)] with z hi ht dis
  have hs : start ∉ (cfg z).1 := fun h => Set.disjoint_left.mp dis h (mem_singleton start)
  intro n
  have h := (free_projected_history mD bounded start fallback hf hi hs ht (n+1)).1
  simpa only [ProtectedPolicy.history,Fin.snoc_last,ProtectedPolicy.queryTrace,freeProjectedHistory,Fin.val_last] using congrFun h (Fin.last n)

end Capacity.Paper62
