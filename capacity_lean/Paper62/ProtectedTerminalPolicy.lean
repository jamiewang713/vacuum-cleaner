import Paper62.ContinuationValue
import Paper62.ProtectedHistorySpace

/-! Applying measurable optimization to the actual last query from an
arbitrary local history. The distribution of histories is arbitrary.
The payoff uses the conditional fresh Poisson search in the untested region. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical

namespace Capacity.Paper62

def admissibleQueryAction {d : ℕ} (D : Set (Space d)) :
    (n : ℕ) → Set (QueryHistory d n × (Space d × ℝ≥0))
  | 0 => {p | (p.2.2:ℝ) ∈ feasibleQueryRadii D p.2.1}
  | n+1 => {p | (p.1 (Fin.last n)).NextCenter D p.2.1 ∧ (p.2.2:ℝ) ∈ feasibleQueryRadii D p.2.1}

theorem measurableSet_admissibleQueryAction {d : ℕ} {D : Set (Space d)} (hD : IsOpen D) (n : ℕ) :
    MeasurableSet (admissibleQueryAction D n) := by
  cases n with
  | zero => exact (measurableSet_protected_action hD).preimage measurable_snd
  | succ n =>
    let f (p : QueryHistory d (n+1) × (Space d × ℝ≥0)) := (p.1 (Fin.last n),p.2)
    have mf : Measurable f :=
      (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd)
    exact (measurableSet_protected_next_action hD).preimage mf

theorem exists_fallback_action {d : ℕ} {D : Set (Space d)} {e : Space d} (he : e ∉ D) (n : ℕ) :
    ∃ a : QueryHistory d n → Space d × ℝ≥0, Measurable a ∧ ∀ h, (h,a h) ∈ admissibleQueryAction D n := by
  cases n with
  | zero => exact ⟨fun _ => (e,0),measurable_const,fun _ => ⟨le_rfl,fun h => (he h).elim⟩⟩
  | succ n =>
    let action : QueryOutcome d → Space d × ℝ≥0 := Sum.elim (fun w => (w,nndist w e)) (fun _ => (e,0))
    have ma : Measurable action := (measurable_id.prodMk (measurable_id.nndist measurable_const)).sumElim measurable_const
    refine ⟨fun h => action (h (Fin.last n)).outcome,
      ma.comp (ProtectedQuery.measurable_outcome.comp (measurable_pi_apply _)),?_⟩
    intro h
    cases hz : (h (Fin.last n)).discovery with
    | none =>
      change (h (Fin.last n)).NextCenter D _ ∧ _
      simp only [ProtectedQuery.NextCenter,ProtectedQuery.outcome,hz,Option.elim_none,action,Sum.elim_inr]
      exact ⟨he,le_rfl,fun h => (he h).elim⟩
    | some w =>
      change (h (Fin.last n)).NextCenter D _ ∧ _
      simp only [ProtectedQuery.NextCenter,ProtectedQuery.outcome,hz,Option.elim_some,action,Sum.elim_inl]
      exact ⟨trivial,dist_nonneg,fun _ => ⟨e,he,rfl⟩⟩

def terminalQueryReward {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cfg : Ω → Configuration d) (D : Set (Space d)) (B : Set (QueryHistory d (n+1)))
    (p : QueryHistory d n × (Space d × ℝ≥0)) : ℝ :=
  μ.real {ω | Fin.snoc p.1 (queryRecord p.2.1 p.2.2
    (protectedSearch (unseenRegion D p.1) p.2.1 p.2.2 (cfg ω))) ∈ B}

theorem measurable_terminalQueryReward {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    {D : Set (Space d)} (hD : MeasurableSet D) {B : Set (QueryHistory d (n+1))} (hB : MeasurableSet B) :
    Measurable (terminalQueryReward μ cfg D B) := by
  let := hp.isProbabilityMeasure
  let Z := QueryHistory d n × (Space d × ℝ≥0)
  let q (p : Z × Ω) := queryRecord p.1.2.1 p.1.2.2
    (protectedSearch (unseenRegion D p.1.1) p.1.2.1 p.1.2.2 (cfg p.2))
  have mq : Measurable q := ProtectedQuery.measurable_record measurable_fst.snd.fst measurable_fst.snd.snd
    (measurable_protectedSearch (U := fun p : Z × Ω => unseenRegion D p.1.1) (hc.comp measurable_snd)
      ((measurableSet_unseenRegion hD).preimage ((measurable_fst.fst.comp measurable_fst).prodMk measurable_snd))
      measurable_fst.snd.fst measurable_fst.snd.snd)
  exact (measurable_measure_prodMk_left (ν := μ)
    (hB.preimage (ProtectedPolicy.measurable_snoc_history measurable_fst.fst mq))).ennreal_toReal

/-- One remaining query with a Borel terminal event. For each law of
the completed history, a single admissible Borel choice of action
attains the local Poisson value within ε almost everywhere. -/
theorem protected_terminal_policy {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    {D : Set (Space d)} (hD : IsOpen D) (he : Dᶜ.Nonempty)
    {B : Set (QueryHistory d (n+1))} (hB : MeasurableSet B)
    (ρ : Measure (QueryHistory d n)) [IsFiniteMeasure ρ] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : QueryHistory d n → Space d × ℝ≥0, Measurable a ∧
      (∀ h, (h,a h) ∈ admissibleQueryAction D n) ∧ ∀ᵐ h ∂ρ,
        continuationValue (admissibleQueryAction D n) (terminalQueryReward μ cfg D B) h <
          terminalQueryReward μ cfg D B (h,a h) + ε := by
  let := hp.isProbabilityMeasure
  let := upgradeStandardBorel (QueryHistory d n)
  obtain ⟨e,he⟩ := he
  obtain ⟨base,mb,hbase⟩ := exists_fallback_action he n
  have mG := measurableSet_admissibleQueryAction hD n
  have mQ := measurable_terminalQueryReward hp hc hD.measurableSet hB
  apply measurable_nearOptimal_continuation ρ mG (fun _ _ => measureReal_le_one) _ base mb hbase hε
  intro t
  exact (mG.inter (measurableSet_lt measurable_const mQ)).analyticSet

end Capacity.Paper62
