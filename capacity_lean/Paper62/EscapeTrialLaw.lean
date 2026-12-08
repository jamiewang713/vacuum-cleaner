import Paper62.EscapeActive

/-! Lower bounds for escape trials on the original protected play, tested
against events observed through the marked discovery. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d n : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem continuation_probability_lower_bound {D : Set (Space d)}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (π : ProtectedPolicy d D E)
    (hD : MeasurableSet D) (hb : Bornology.IsBounded D) (ν : Measure E) [IsProbabilityMeasure ν]
    (n H : ℕ) {B : Set (E × QueryHistory d n)} (mB : MeasurableSet B)
    {F : Set (QueryHistory d (n+H))} (mF : MeasurableSet F) (p : ℝ≥0∞)
    (h : ∀ s ∈ B, p ≤ μ {ω | π.continueFrom s.1 s.2 (cfg ω) H ∈ F}) :
    let M := ν.prod μ
    let S (v : E × Ω) := (v.1,π.history v.1 (cfg v.2) n)
    p * M (S ⁻¹' B) ≤ M {v | S v ∈ B ∧ π.history v.1 (cfg v.2) (n+H) ∈ F} := by
  intro M S
  have mS : Measurable S := measurable_fst.prodMk ((π.measurable_history hD n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd)))
  have law := π.continuation_event_integral hp hc hD hb ν n H (mB.prod mF)
  change M {v | S v ∈ B ∧ π.history v.1 (cfg v.2) (n+H) ∈ F} =
    ∫⁻ s, μ {ω | s ∈ B ∧ π.continueFrom s.1 s.2 (cfg ω) H ∈ F} ∂M.map S at law
  rw [law,← Measure.map_apply mS mB,← lintegral_indicator_const mB]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ B
  · simpa [hs] using h s hs
  · simp [hs]

/-- Conditional buffered escape at an actual active discovery, in the
event-test form. The past test can impose earlier selections and failures. -/
theorem buffered_marked_trial (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (o : Space d) (R : ℝ) {U : Set (Space d)} (mU : MeasurableSet U)
    (x : Space d) (r : ℝ) (π : ProtectedPolicy d (ball o R) E)
    (ν : Measure E) [IsProbabilityMeasure ν] (m H : ℕ) (p : ℝ≥0∞)
    {B : Set (E × QueryHistory d (n+1))} (mB : MeasurableSet B)
    (marked : ∀ s ∈ B, ∃ (h : QueryHistory d n) (c w : Space d),
      s.2 = Fin.snoc h (queryRecord c 0 (.inl w)) ∧ w ∈ ball o R ∧
      w ∈ bufferedActive μ cfg (ball o R) U x r m H p h c) :
    let M := ν.prod μ
    let S (v : E × Ω) := (v.1,π.history v.1 (cfg v.2) (n+1))
    p * M (S ⁻¹' B) ≤ M {v | S v ∈ B ∧ π.history v.1 (cfg v.2) ((n+1)+H) ∈
      escapeDiscoveryEvent (ball x (3*r)) U (n+1) m H} := by
  apply π.continuation_probability_lower_bound hp hc measurableSet_ball isBounded_ball ν (n+1) H mB
    (measurableSet_escapeDiscoveryEvent measurableSet_ball mU ..) p
  intro s hs
  obtain ⟨h,c,w,he,hw,ha⟩ := marked s hs
  rw [he]
  exact π.buffered_active_discovery_escape hp hd o R mU x r s.1 h c hw m H p ha

theorem unbuffered_marked_trial (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (o : Space d) (R : ℝ) {U Q : Set (Space d)} (mU : MeasurableSet U)
    (mQ : MeasurableSet Q) (π : ProtectedPolicy d (ball o R) E)
    (ν : Measure E) [IsProbabilityMeasure ν] (m H : ℕ) (p : ℝ≥0∞)
    {B : Set (E × QueryHistory d (n+1))} (mB : MeasurableSet B)
    (marked : ∀ s ∈ B, ∃ (h : QueryHistory d n) (c w : Space d),
      s.2 = Fin.snoc h (queryRecord c 0 (.inl w)) ∧ w ∈ ball o R ∧
      w ∈ unbufferedActive μ cfg (ball o R) U Q m H p h c) :
    let M := ν.prod μ
    let S (v : E × Ω) := (v.1,π.history v.1 (cfg v.2) (n+1))
    p * M (S ⁻¹' B) ≤ M {v | S v ∈ B ∧ π.history v.1 (cfg v.2) ((n+1)+H) ∈
      escapeDiscoveryEvent Q U (n+1) m H} := by
  apply π.continuation_probability_lower_bound hp hc measurableSet_ball isBounded_ball ν (n+1) H mB
    (measurableSet_escapeDiscoveryEvent mQ mU ..) p
  intro s hs
  obtain ⟨h,c,w,he,hw,ha⟩ := marked s hs
  rw [he]
  exact π.unbuffered_active_discovery_escape hp hd o R mU mQ s.1 h c hw m H p ha

end Capacity.Paper62.ProtectedPolicy

namespace Capacity.Paper62

/-- A successful escape spends at least half the horizon in discoveries
in U. From lag m through H it rules out any new mark supported in Q,
including one chosen from the intervening history. -/
theorem escapeDiscoveryEvent_spend_and_exclude {d n m H : ℕ} {Q U : Set (Space d)}
    {g : QueryHistory d (n+H)} (he : g ∈ escapeDiscoveryEvent Q U n m H)
    (M : Fin H → Set (Space d)) (hM : ∀ i, M i ⊆ Q) :
    H/2 ≤ (Finset.univ.filter fun i : Fin H => ∃ w ∈ U, (g (Fin.natAdd n i)).discovery = some w).card ∧
      ∀ i : Fin H, m ≤ i.val+1 → ∀ w ∈ M i, (g (Fin.natAdd n i)).discovery ≠ some w := by
  constructor
  · let j (i : Fin (H/2)) : Fin H := ⟨H-H/2+i.val,by have := i.isLt; omega⟩
    rw [← Fintype.card_fin (H/2),← Finset.card_univ]
    apply Finset.card_le_card_of_injOn j
    · intro i _
      obtain ⟨w,hw,_,hU⟩ := he (j i)
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,w,hU (by dsimp [j]; omega),hw⟩
    · intro i _ k _ hik
      apply Fin.ext
      have h := congrArg Fin.val hik
      dsimp [j] at h
      omega
  · intro i hi w hw h
    obtain ⟨z,hz,hQ,_⟩ := he i
    exact hQ hi ((Option.some.inj (h.symm.trans hz)) ▸ hM i hw)

end Capacity.Paper62
