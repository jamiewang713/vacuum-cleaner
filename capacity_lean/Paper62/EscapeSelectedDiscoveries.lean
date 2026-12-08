import Paper62.EscapeTrialRecords
import Paper62.EscapeSelectionBudget

/-! Repeated escape trials on the original protected play, with a budget
on the number of actual discoveries in U. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {D : Set (Space d)} {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem markedCount_eq_active_records (π : ProtectedPolicy d D E) (mark : QueryMark d E)
    (e : E) (q : Configuration d) (N : ℕ) :
    (markedTotals D mark N (e,π.history e q N)).2 =
      ((Finset.range N).filter fun n => (e,π.history e q (n+1)) ∈ π.activeDiscoveryPast mark n).card := by
  induction N with
  | zero => simp [markedTotals]
  | succ n ih =>
    let h := π.history e q n
    let a := π.action n (e,h)
    let O := protectedSearch (unseenRegion D h) a.1 a.2 q
    let W := newlyMarked D mark (e,h)
    have add := Finset.sum_range_succ (fun k => if (e,π.history e q (k+1)) ∈ π.activeDiscoveryPast mark k then 1 else (0:ℕ)) n
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter] at ih ⊢
    rw [add]
    change (markedTotals D mark (n+1) (e,Fin.snoc h (queryRecord a.1 a.2 O))).2 = _
    rw [markedTotals_snoc]
    change (markedTotals D mark n (e,h)).2 + _ = _ + _
    rw [show (markedTotals D mark n (e,h)).2 = _ from ih]
    congr 1
    change queryMarkedCount W (queryRecord a.1 a.2 O).outcome =
      if (e,Fin.snoc h (queryRecord a.1 a.2 O)) ∈ π.activeDiscoveryPast mark n then 1 else 0
    cases O with
    | inr u => cases u; simp [activeDiscoveryPast,Fin.init_snoc,markedIncrement,queryRecord,ProtectedQuery.outcome,queryMarkedCount]
    | inl w =>
      by_cases hw : w ∈ W <;>
        simp [activeDiscoveryPast,Fin.init_snoc,markedIncrement,queryRecord,ProtectedQuery.outcome,queryMarkedCount,
          W,a,h] at hw ⊢ <;> simp_all

/-- Single-level estimate before any observation index with the given
spending budget. The conditional lower bound concerns the continuation
on a fresh cloud from a fixed, already realized discovery. -/
theorem marked_discovery_budget_tail (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (mark : QueryMark d E)
    (hmk : ∀ n, MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1})
    {Q U : Set (Space d)} (mQ : MeasurableSet Q) (mU : MeasurableSet U)
    (inside : ∀ n s, mark n s ⊆ Q) {m H : ℕ} (hm : 0 < m) (hH : 0 < H/2)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (trial : ∀ n (s : E × QueryHistory d n) w, w ∈ newlyMarked D mark s →
      let g := Fin.snoc s.2 (queryRecord (π.action n s).1 0 (.inl w))
      ENNReal.ofReal p ≤ μ {ω | π.continueFrom s.1 g (cfg ω) H ∈ escapeDiscoveryEvent Q U (n+1) m H})
    (K N : ℕ) :
    (ν.prod μ) {v | ∃ τ : ℕ, protectedCount (π.queryTrace v.1 (cfg v.2)) τ U ≤ K ∧
      m*N ≤ (markedTotals D mark τ (π.observedPast cfg τ v)).2} ≤
      ENNReal.ofReal (Real.exp (((K/(H/2)+1 : ℕ) : ℝ) - p*N/2)) := by
  let := hp.isProbabilityMeasure
  let M := ν.prod μ
  let f := π.discoveryFiltration hc hD
  let W (v : E × Ω) (n : ℕ) := (π.queryTrace v.1 (cfg v.2) n).outcome
  let S := π.observedPast cfg
  let act (v : E × Ω) (n : ℕ) := S (n+1) v ∈ π.activeDiscoveryPast mark n
  have mact n : MeasurableSet[f n] {v | act v n} :=
    (π.measurableSet_activeDiscoveryPast hD mark n (hmk n)).preimage (comap_measurable (S (n+1)))
  have localHit (v : E × Ω) (n : ℕ) (ha : act v n) : W v n ∈ hitRegion Q := by
    obtain ⟨w,hw,he⟩ := π.activeDiscoveryPast_hit mark ha
    have hv := congrArg (fun h : QueryHistory d (n+1) => (h (Fin.last n)).outcome) he
    simp only [S,observedPast,history,Fin.snoc_last,queryRecord,ProtectedQuery.outcome,Option.elim] at hv
    exact ⟨w,inside n _ hw.2,hv.symm⟩
  have access (n : ℕ) (B : Set (E × Ω)) (mB : MeasurableSet[f n] B) :
      ENNReal.ofReal p * M (B ∩ {v | act v n}) ≤ M (B ∩ {v | act v n} ∩
        {v | countingSuccess (W v) (hitRegion Q) (hitRegion U) m H (H/2) n}) := by
    obtain ⟨C,mC,rfl⟩ := MeasurableSpace.measurableSet_comap.mp mB
    let A := C ∩ π.activeDiscoveryPast mark n
    have ma : MeasurableSet A := mC.inter (π.measurableSet_activeDiscoveryPast hD mark n (hmk n))
    have bound := π.continuation_probability_lower_bound hp hc hD hb ν (n+1) H ma
      (measurableSet_escapeDiscoveryEvent mQ mU (n+1) m H) (ENNReal.ofReal p) (by
        intro s hs
        obtain ⟨w,hw,he⟩ := π.activeDiscoveryPast_hit mark hs.2
        have ht := trial n (s.1,Fin.init s.2) w hw
        change ENNReal.ofReal p ≤ μ {ω | π.continueFrom s.1 s.2 (cfg ω) H ∈ _}
        exact he ▸ ht)
    apply bound.trans (measure_mono ?_)
    rintro v ⟨hc,he⟩
    exact ⟨hc,π.escape_implies_countingSuccess v.1 (cfg v.2) Q U hm he⟩
  have h := separated_active_count_tail M f W (π.measurable_trace_outcome hc hD) act mact
    (measurableSet_hitRegion mQ) (measurableSet_hitRegion mU) localHit hm hH H K N hp₀ hp₁ access
  apply le_trans (measure_mono ?_) h
  rintro v ⟨τ,hv,hc⟩
  exact ⟨τ,π.occupationBefore_trace v.1 (cfg v.2) U τ ▸ hv,
    (π.markedCount_eq_active_records mark v.1 (cfg v.2) τ) ▸ hc⟩

end Capacity.Paper62.ProtectedPolicy
