import Paper62.SpentTrialCount
import Paper62.ChildWindowWitness

/-! Trial selection uses only the query history through the candidate landing. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {ι : Type*}

theorem measurableSet_childTrialOrigin (G : Finset ι) (b : ι → Space d) (o : Space d) (R r s₀ : ℝ) (n : ℕ) :
    MeasurableSet {tr | childTrialOrigin G b o R r s₀ tr n} := by
  let w (tr : ℕ → ProtectedQuery d) : Space d := (tr n).outcome.elim id (fun _ => 0)
  have mw : Measurable w := (measurable_id.sumElim measurable_const).comp
    (ProtectedQuery.measurable_outcome.comp (measurable_pi_apply n))
  let Q := ⋃ i∈G, ball (b i) (2*r)
  have mq : MeasurableSet Q := G.measurableSet_biUnion fun i _ => measurableSet_ball
  have eq : {tr | childTrialOrigin G b o R r s₀ tr n} =
      {tr : ℕ → ProtectedQuery d | (tr n).outcome∈hitRegion Q} ∩
      {tr | ∀ x∈Icc s₀ R, protectedMass (ball o (4*R)) tr (n+1) (ball (w tr) x)≤ENNReal.ofReal (x^6)} := by
    ext tr
    cases h : (tr n).discovery <;> simp [childTrialOrigin,parentRelaxedLanding,hitRegion,
      ProtectedQuery.outcome,w,h,Q,and_comm]
  rw [eq]
  exact ((measurableSet_hitRegion mq).preimage (ProtectedQuery.measurable_outcome.comp (measurable_pi_apply n))).inter
    (measurableSet_all_relaxed_radii isBounded_ball measurable_id (n+1) mw s₀ R)

theorem ProtectedPolicy.childTrialOrigin_adapted {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {o : Space d} {R : ℝ} (π : ProtectedPolicy d (ball o (4*R)) E) {cfg : Ω → Configuration d} (hc : Measurable cfg)
    (G : Finset ι) (b : ι → Space d) (r s₀ : ℝ) (n : ℕ) :
    MeasurableSet[π.discoveryFiltration hc measurableSet_ball n]
      {z : E × Ω | childTrialOrigin G b o R r s₀ (π.queryTrace z.1 (cfg z.2)) n} := by
  let extend (h : E × QueryHistory d (n+1)) := queryHistoryTrace h.2
  have me : Measurable extend := (measurable_queryHistoryTrace (n+1)).comp measurable_snd
  have eq : {z : E × Ω | childTrialOrigin G b o R r s₀ (π.queryTrace z.1 (cfg z.2)) n} =
      (π.observedPast cfg (n+1)) ⁻¹' (extend ⁻¹' {t | childTrialOrigin G b o R r s₀ t n}) := by
    ext z
    let tr := π.queryTrace z.1 (cfg z.2)
    let t := extend (π.observedPast cfg (n+1) z)
    have agree (j : ℕ) (hj : j<n+1) : t j=tr j := by
      simp only [t,extend,ProtectedPolicy.observedPast,queryHistoryTrace,dif_pos hj,π.history_apply_trace,tr]
    change childTrialOrigin G b o R r s₀ tr n ↔ childTrialOrigin G b o R r s₀ t n
    simp only [childTrialOrigin,parentRelaxedLanding,agree n (by omega),protectedMass_congr_queries agree]
  rw [eq]
  exact ((measurableSet_childTrialOrigin G b o R r s₀ n).preimage me).preimage (comap_measurable _)

end Capacity.Paper62

