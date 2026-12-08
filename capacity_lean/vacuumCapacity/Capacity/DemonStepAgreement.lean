import Capacity.DemonPairStep

/-! Pathwise agreement for sequential fresh searches. An auxiliary exploration
with less old history controls failure: as long as its chosen point misses
the extra old set, both next searches and their new swept balls agree. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

theorem next_exterior (π : Policy d D E) (e : E) (n : ℕ)
    (r : Record d) (q : Configuration d) :
    next (exteriorConfiguration n r q).1 π n e r =
      nearestUnvisited (q.1 \ closure (history r n)) (center π n e r) ∅ := by
  unfold next
  congr 1
  change (q.1 ∩ (closure (history r n))ᶜ) \ history r n = q.1 \ closure (history r n)
  ext z
  simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun hz => h.2 (subset_closure hz)⟩⟩

theorem resampledStep_endpoint (π : Policy d D E) (n : ℕ)
    (o : E × Record d) (q : Configuration d) :
    (resampledStep π n (o, q)).2.2 (n + 1) =
      next (exteriorConfiguration n o.2 q).1 π n o.1 o.2 := by
  simp only [resampledStep, observed_endpoint, advance, Function.update_self]

theorem resampledStep_history (π : Policy d D E) (n : ℕ)
    (o : E × Record d) (q : Configuration d) :
    history (resampledStep π n (o, q)).2 (n + 1) = history o.2 n ∪
      ({(resampledStep π n (o, q)).2.2 (n + 1)} ∪
        ({center π n o.1 o.2} ∪ ball (center π n o.1 o.2)
          (dist (center π n o.1 o.2) ((resampledStep π n (o, q)).2.2 (n + 1))))) := by
  rw [resampledStep_endpoint]
  exact (history_observed _ _).trans (advance_history _ π _ _ _)

theorem resampledStep_agreement_of_extra_history
    {D' : Set (Space d)} {E' : Type*} [MeasurableSpace E']
    (π : Policy d D E) (π' : Policy d D' E') (n m : ℕ)
    (o : E × Record d) (o' : E' × Record d) (q : Configuration d) (hi : q.1.Infinite)
    (F : Set (Space d)) (hh : history o.2 n = F ∪ history o'.2 m)
    (hc : center π n o.1 o.2 = center π' m o'.1 o'.2)
    (ha : (resampledStep π' m (o', q)).2.2 (m + 1) ∉ closure F) :
    (resampledStep π n (o, q)).2.2 (n + 1) =
      (resampledStep π' m (o', q)).2.2 (m + 1) ∧
    history (resampledStep π n (o, q)).2 (n + 1) =
      F ∪ history (resampledStep π' m (o', q)).2 (m + 1) := by
  have hs : q.1 \ closure (history o.2 n) =
      (q.1 \ closure (history o'.2 m)) \ closure F := by
    rw [hh, closure_union]
    ext z
    simp only [mem_sdiff, mem_union]
    tauto
  have hi' := infinite_sdiff_of_locallyFinite q.2 hi (history_bounded o'.2 m).closure
  have hn : (resampledStep π n (o, q)).2.2 (n + 1) =
      (resampledStep π' m (o', q)).2.2 (m + 1) := by
    rw [resampledStep_endpoint, next_exterior] at ha ⊢
    rw [hs, hc, resampledStep_endpoint, next_exterior]
    exact nearestUnvisited_erase_of_not_mem (q.2.mono sdiff_subset) hi' _ ∅ ha
  refine ⟨hn, ?_⟩
  rw [resampledStep_history, resampledStep_history, hh, hc, hn, union_assoc]

theorem commonStep_agreement_of_extra_history
    {D' : Set (Space d)} {E' : Type*} [MeasurableSpace E']
    (π : Policy d D E) (π' : Policy d D' E') (n m : ℕ)
    (o : E × Record d) (o' : E' × Record d) (q : Configuration d) (hi : q.1.Infinite)
    (F : Set (Space d)) (hh : history o.2 n = F ∪ history o'.2 m)
    (hx : o.2.2 n = o'.2.2 m)
    (hc : center π n o.1 o.2 = center π' m o'.1 o'.2)
    (ha : (commonStep π' m (o', q)).2.2 (m + 1) ∉ closure F) :
    (commonStep π n (o, q)).2.2 (n + 1) =
      (commonStep π' m (o', q)).2.2 (m + 1) ∧
    history (commonStep π n (o, q)).2 (n + 1) =
      F ∪ history (commonStep π' m (o', q)).2 (m + 1) := by
  unfold commonStep at ha ⊢
  rw [hx]
  exact resampledStep_agreement_of_extra_history π π' n m o o'
    (translateConfiguration (o'.2.2 m) q) (hi.image (fun _ _ _ _ h => add_left_cancel h))
    F hh hc ha

def commonStepRun (π : Policy d D E) (n : ℕ) (o : E × Record d)
    (Q : ℕ → Configuration d) : ℕ → E × Record d
  | 0 => o
  | k + 1 => commonStep π (n + k) (commonStepRun π n o Q k, Q k)

/-- The deterministic agreement criterion works for a different fresh
configuration at every search; no fixed shared environment is assumed. -/
theorem commonStepRun_agreement_of_avoids
    {E' : Type*} [MeasurableSpace E']
    (π : Policy d D E) (n m : ℕ) (o : E × Record d) (o' : E' × Record d)
    (Q : ℕ → Configuration d) (hi : ∀ k, (Q k).1.Infinite)
    (F : Set (Space d)) (hh : history o.2 n = F ∪ history o'.2 m)
    (hx : o.2.2 n = o'.2.2 m) (H : ℕ)
    (hinside : ∀ k < H, (commonStepRun (stay D E') m o' Q k).2.2 (m + k) ∈ D)
    (havoid : ∀ k, 1 ≤ k → k ≤ H →
      (commonStepRun (stay D E') m o' Q k).2.2 (m + k) ∉ closure F) :
    (commonStepRun π n o Q H).2.2 (n + H) =
      (commonStepRun (stay D E') m o' Q H).2.2 (m + H) ∧
    history (commonStepRun π n o Q H).2 (n + H) =
      F ∪ history (commonStepRun (stay D E') m o' Q H).2 (m + H) := by
  induction H with
  | zero => exact ⟨hx, hh⟩
  | succ H ih =>
      have hp := ih (fun k hk => hinside k (by omega))
        (fun k hk hkH => havoid k hk (by omega))
      have hc : center π (n + H) (commonStepRun π n o Q H).1
          (commonStepRun π n o Q H).2 =
        center (stay D E') (m + H) (commonStepRun (stay D E') m o' Q H).1
          (commonStepRun (stay D E') m o' Q H).2 := by
        rw [center_inside π _ _ _ (hp.1.symm ▸ hinside H (by omega)), center_stay]
        exact hp.1
      have h := commonStep_agreement_of_extra_history π (stay D E') (n + H) (m + H)
        (commonStepRun π n o Q H) (commonStepRun (stay D E') m o' Q H) (Q H) (hi H)
        F hp.2 hp.1 hc (by
          simpa only [commonStepRun, Nat.add_succ] using (havoid (H + 1) (by omega) le_rfl))
      simpa only [commonStepRun, Nat.add_succ] using h

end Demon
end Capacity
