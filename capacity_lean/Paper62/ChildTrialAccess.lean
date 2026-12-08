import Paper62.SpentChildUnion

/-! Integrate a fresh escape estimate at each realized relaxed landing
against the actual protected discovery filtration. -/
noncomputable section
open MeasureTheory Metric Set
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem child_trial_access_of_escapes {d : ℕ} {ι E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (poisson : UnitPoissonCountLaw μ cfg)
    (hc : Measurable cfg) (hd : 0<d) (S : Finset ι) (c : ι → Space d) (o : Space d) (R r s₀ : ℝ)
    (m H : ℕ) (hm : 0<m) (p : ℝ) (π : ProtectedPolicy d (ball o (4*R)) E) (ν : Measure E) [IsProbabilityMeasure ν]
    (fresh : ∀ (e : E) (q : Configuration d) (n : ℕ) (w : Space d) (i : ι), i∈S → w∈ball (c i) (2*r) →
      let tr := π.queryTrace e q
      (tr n).discovery=some w → (∀ s∈Icc s₀ R, protectedMass (ball o (4*R)) tr (n+1) (ball w s)≤ENNReal.ofReal (s^6)) →
      ENNReal.ofReal p≤escapeProbability μ cfg (ball o (4*R)) (ball o R) (⋃ i∈S,ball (c i) (2*r))
        (protectedHistory (ball o (4*R)) tr (n+1)) m H w) :
    childTrialAccess S c r s₀ m H p π ν μ hc := by
  let D := ball o (4*R)
  let U := ball o R
  let Q := ⋃ i∈S,ball (c i) (2*r)
  have mQ : MeasurableSet Q := S.measurableSet_biUnion fun _ _ => measurableSet_ball
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have bd : volume (frontier D)=0 := measure_mono_null frontier_ball_subset_sphere (Measure.addHaar_sphere volume _ _)
  intro n A ma
  let tr (z : E × Ω) := π.queryTrace z.1 (cfg z.2)
  let cand := {z : E × Ω | childTrialOrigin S c o R r s₀ (tr z) n}
  let past := π.observedPast cfg (n+1)
  have mc := π.childTrialOrigin_adapted hc S c r s₀ n
  change MeasurableSet[π.discoveryFiltration hc measurableSet_ball n] cand at mc
  obtain ⟨B,mB,eq⟩ := (ma.inter mc : MeasurableSet[MeasurableSpace.comap past inferInstance] (A ∩ cand))
  let F := escapeDiscoveryEvent Q U (n+1) m H
  have mF : MeasurableSet F := measurableSet_escapeDiscoveryEvent mQ measurableSet_ball _ _ _
  let prob (s : E × QueryHistory d (n+1)) := μ {z | π.continueFrom s.1 s.2 (cfg z) H ∈ F}
  have mp : Measurable prob := measurable_measure_prodMk_left (ν:=μ)
    (mF.preimage ((π.measurable_continueFrom measurableSet_ball (n+1) H).comp (measurable_fst.prodMk (hc.comp measurable_snd))))
  let good := B ∩ {s | ENNReal.ofReal p≤prob s}
  have mg : MeasurableSet good := mB.inter (measurableSet_le measurable_const mp)
  have actual (z : E × Ω) (hz : z∈cand) : ENNReal.ofReal p≤prob (past z) := by
    obtain ⟨⟨w,hit,relaxed⟩,i,hi,v,near,found⟩ := hz
    have same : v=w := Option.some.inj (found.symm.trans hit)
    subst v
    have bound := fresh z.1 (cfg z.2) n w i hi near hit relaxed
    have next := π.next_center n (z.1,π.history z.1 (cfg z.2) (n+1))
    change (π.history z.1 (cfg z.2) (n+1) (Fin.last n)).NextCenter D (π.action (n+1) (past z)).1 at next
    rw [π.history_apply_trace] at next
    change (tr z n).NextCenter D _ at next
    have center : (π.action (n+1) (past z)).1=w := by simpa only [ProtectedQuery.NextCenter,hit] using next
    have spec := π.observe_feasible n z.1 (π.history z.1 (cfg z.2) n) (cfg z.2)
    change (tr z n).Feasible D at spec
    simp only [ProtectedQuery.Feasible,hit] at spec
    have hist : completedSweep D (π.history z.1 (cfg z.2) (n+1))=protectedHistory D (tr z) (n+1) := by
      have h : π.history z.1 (cfg z.2) (n+1)=(fun i : Fin (n+1) => tr z i) := funext (π.history_apply_trace z.1 (cfg z.2) (n+1))
      rw [h,completedSweep_eq_protectedHistory]
    have cont := π.escapeProbability_le_discoveries poisson hd bd (U:=U) measurableSet_ball mQ
      z.1 (π.history z.1 (cfg z.2) (n+1)) center spec.1 m H
    rw [hist] at cont
    exact bound.trans cont
  have obs : past ⁻¹' good=A ∩ cand := by
    ext z
    change (z∈past ⁻¹' B ∧ ENNReal.ofReal p≤prob (past z)) ↔ z∈A ∩ cand
    rw [eq]; exact ⟨And.left,fun h => ⟨h,actual z h.2⟩⟩
  have integrated := π.continuation_probability_lower_bound poisson hc measurableSet_ball isBounded_ball ν (n+1) H mg mF
    (ENNReal.ofReal p) (fun s hs => hs.2)
  change ENNReal.ofReal p*(ν.prod μ) (past ⁻¹' good)≤(ν.prod μ) {z | z∈past ⁻¹' good ∧ π.history z.1 (cfg z.2) ((n+1)+H)∈F} at integrated
  rw [obs] at integrated
  apply integrated.trans (measure_mono ?_)
  rintro z ⟨hz,success⟩
  exact ⟨hz,π.escape_implies_countingSuccess z.1 (cfg z.2) Q U hm success⟩

end Capacity.Paper62

