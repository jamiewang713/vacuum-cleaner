import Paper62.EscapeTrialLaw
import Paper62.MarkedPlayMaximal
import Paper62.ProtectedHistorySpace
import Capacity.OpportunityInformation

/-! Expressing escapes and spending in the filtration of completed
records. Index zero is the first query, and the origin of a trial is its
discovery record. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62

def hitRegion {d : ℕ} (S : Set (Space d)) : Set (QueryOutcome d) := Sum.inl '' S

theorem measurableSet_hitRegion {d : ℕ} {S : Set (Space d)} (hS : MeasurableSet S) :
    MeasurableSet (hitRegion S) := measurableSet_sum_iff.mpr
  ⟨by simpa [hitRegion,Sum.inl_injective.preimage_image] using hS,by simp [hitRegion]⟩

theorem outcome_mem_hitRegion {d : ℕ} (a : ProtectedQuery d) (S : Set (Space d)) :
    a.outcome ∈ hitRegion S ↔ ∃ w ∈ S, a.discovery = some w := by
  cases he : a.discovery <;> simp [hitRegion,ProtectedQuery.outcome,he]

namespace ProtectedPolicy
variable {d : ℕ} {D : Set (Space d)} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

def queryTrace (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (n : ℕ) :=
  π.observe n e (π.history e q n) q

theorem history_apply_trace (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (n : ℕ) (i : Fin n) : π.history e q n i = π.queryTrace e q i.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [history,Fin.snoc_last,Fin.val_last,queryTrace]
    · simpa only [history,Fin.snoc_castSucc,Fin.val_castSucc] using ih j

def discoveryFiltration (π : ProtectedPolicy d D E) {cfg : Ω → Configuration d}
    (hc : Measurable cfg) (hD : MeasurableSet D) :
    Filtration ℕ (inferInstance : MeasurableSpace (E × Ω)) where
  seq n := π.playFiltration hc hD (n+1)
  mono' := fun _ _ h => (π.playFiltration hc hD).mono (Nat.succ_le_succ h)
  le' n := (π.playFiltration hc hD).le (n+1)

theorem measurable_trace_outcome (π : ProtectedPolicy d D E) {cfg : Ω → Configuration d}
    (hc : Measurable cfg) (hD : MeasurableSet D) (n : ℕ) :
    Measurable[π.discoveryFiltration hc hD n] (fun v : E × Ω => (π.queryTrace v.1 (cfg v.2) n).outcome) := by
  have ms : Measurable[π.discoveryFiltration hc hD n] (π.observedPast cfg (n+1)) := comap_measurable _
  have ma := ProtectedQuery.measurable_outcome.comp ((measurable_pi_apply (Fin.last n)).comp ms.snd)
  simpa only [Function.comp_def,observedPast,history,Fin.snoc_last,queryTrace] using ma

theorem occupationBefore_trace (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (U : Set (Space d)) (τ : ℕ) :
    (occupationBefore (fun n => (π.queryTrace e q n).outcome) (hitRegion U) τ).card =
      protectedCount (π.queryTrace e q) τ U := by
  simp only [occupationBefore,protectedCount,outcome_mem_hitRegion]

theorem escape_implies_countingSuccess (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (Q U : Set (Space d)) {s m H : ℕ} (hm : 0 < m)
    (he : π.history e q ((s+1)+H) ∈ escapeDiscoveryEvent Q U (s+1) m H) :
    countingSuccess (fun n => (π.queryTrace e q n).outcome) (hitRegion Q) (hitRegion U) m H (H/2) s := by
  have esc (i : Fin H) : ∃ w, (π.queryTrace e q ((s+1)+i.val)).discovery = some w ∧
      (m ≤ i.val+1 → w ∉ Q) ∧ (H/2 ≤ i.val+1 → w ∈ U) := by
    simpa only [history_apply_trace,Fin.val_natAdd] using he i
  constructor
  · intro t hlo hhi ht
    let i : Fin H := ⟨t-(s+1),by omega⟩
    have eq : (s+1)+i.val = t := by dsimp [i]; omega
    obtain ⟨w,hw,hq,_⟩ := esc i
    rw [eq] at hw
    obtain ⟨z,hz,heq⟩ := (outcome_mem_hitRegion _ _).mp ht
    exact hq (by dsimp [i]; omega) ((Option.some.inj (heq.symm.trans hw)) ▸ hz)
  · rw [← Finset.card_range (H/2)]
    apply Finset.card_le_card_of_injOn (fun k => (s+1)+(H-H/2+k))
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      let i : Fin H := ⟨H-H/2+k,by omega⟩
      obtain ⟨w,hw,_,hu⟩ := esc i
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,
        (outcome_mem_hitRegion _ _).mpr ⟨w,hu (by dsimp [i]; omega),hw⟩⟩
    · intro a _ b _ hab
      dsimp at hab
      omega

/-- Match the newly marked atom to its actual completed record. The
record equality also describes the valid discovery when testing the
conditional law on a measurable set of abstract histories. -/
def activeDiscoveryPast (π : ProtectedPolicy d D E) (mark : QueryMark d E) (n : ℕ) :
    Set (E × QueryHistory d (n+1)) :=
  {s | let t := (s.1,Fin.init s.2)
       let a := s.2 (Fin.last n)
       0 < (markedIncrement D mark t a).2 ∧ a = queryRecord (π.action n t).1 0 a.outcome}

theorem measurableSet_activeDiscoveryPast (π : ProtectedPolicy d D E) (hD : MeasurableSet D)
    (mark : QueryMark d E) (n : ℕ)
    (hm : MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1}) :
    MeasurableSet (π.activeDiscoveryPast mark n) := by
  let past (s : E × QueryHistory d (n+1)) := (s.1,Fin.init s.2)
  let last (s : E × QueryHistory d (n+1)) := s.2 (Fin.last n)
  have mp : Measurable past := measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i.castSucc).comp measurable_snd)
  have ml : Measurable last := (measurable_pi_apply _).comp measurable_snd
  have mi := (measurable_markedIncrement (mark := mark) hD hm).comp (mp.prodMk ml)
  exact (measurableSet_lt measurable_const mi.snd).inter (measurableSet_eq_fun ml
    (ProtectedQuery.measurable_record (((π.measurable_action n).comp mp).fst) measurable_const
      (ProtectedQuery.measurable_outcome.comp ml)))

theorem activeDiscoveryPast_hit (π : ProtectedPolicy d D E) (mark : QueryMark d E) {n : ℕ}
    {s : E × QueryHistory d (n+1)} (ha : s ∈ π.activeDiscoveryPast mark n) :
    let t := (s.1,Fin.init s.2)
    ∃ w ∈ newlyMarked D mark t, s.2 = Fin.snoc t.2 (queryRecord (π.action n t).1 0 (.inl w)) := by
  intro t
  let a := s.2 (Fin.last n)
  change 0 < queryMarkedCount (newlyMarked D mark t) a.outcome ∧ a = queryRecord (π.action n t).1 0 a.outcome at ha
  cases he : a.outcome with
  | inr u => simp [he,queryMarkedCount] at ha
  | inl w =>
    have hw : w ∈ newlyMarked D mark t := by
      by_contra hn
      simp [he,queryMarkedCount,hn] at ha
    refine ⟨w,hw,?_⟩
    have h := ha.2
    rw [he] at h
    rw [← h]
    exact (Fin.snoc_init_self _).symm

end ProtectedPolicy
end Capacity.Paper62
