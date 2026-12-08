import Paper62.ProtectedPolicyReward
import Paper62.ProtectedBellman

/-! Relating a Bellman step to suprema of expected rewards attained
by genuine admissible strategies on the original cloud. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical

namespace Capacity.Paper62

variable {d n : ℕ} {D : Set (Space d)} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem exists_protectedPolicy (he : Dᶜ.Nonempty) : Nonempty (ProtectedPolicy d D E) := by
  obtain ⟨e,he⟩ := he
  choose a ma ha using exists_fallback_action he
  refine ⟨⟨fun n p => a n p.2,fun n => (ma n).comp measurable_snd,?_,fun n p => (ha (n+1) p.2).1⟩⟩
  intro n p
  cases n with
  | zero => exact (ha 0 p.2).2
  | succ n => exact (ha (n+1) p.2).2.2

def ProtectedPolicy.expectedReward (π : ProtectedPolicy d D E) (μ : Measure Ω) (cfg : Ω → Configuration d)
    (ν : Measure E) (v : QueryHistory d n → ℝ) : ℝ :=
  ∫ p : E × Ω, v (π.history p.1 (cfg p.2) n) ∂ν.prod μ

def protectedStrategyValue (μ : Measure Ω) (cfg : Ω → Configuration d) (D : Set (Space d))
    (ν : Measure E) (v : QueryHistory d n → ℝ) : ℝ :=
  sSup (range fun π : ProtectedPolicy d D E => π.expectedReward μ cfg ν v)

theorem ProtectedPolicy.expectedReward_bounds [IsProbabilityMeasure μ] (π : ProtectedPolicy d D E)
    (cfg : Ω → Configuration d) (ν : Measure E) [IsProbabilityMeasure ν] {v : QueryHistory d n → ℝ}
    (hv : ∀ h, v h ∈ Icc 0 1) : π.expectedReward μ cfg ν v ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (fun _ => (hv _).1),?_⟩
  simpa [ProtectedPolicy.expectedReward] using integral_mono_of_nonneg (μ := ν.prod μ)
    (Filter.Eventually.of_forall fun p : E × Ω => (hv (π.history p.1 (cfg p.2) n)).1)
    (integrable_const (1:ℝ)) (Filter.Eventually.of_forall fun _ => (hv _).2)

theorem expectedReward_le_strategyValue [IsProbabilityMeasure μ] (π : ProtectedPolicy d D E)
    (cfg : Ω → Configuration d) (ν : Measure E) [IsProbabilityMeasure ν]
    {v : QueryHistory d n → ℝ} (hv : ∀ h, v h ∈ Icc 0 1) :
    π.expectedReward μ cfg ν v ≤ protectedStrategyValue μ cfg D ν v :=
  le_csSup (show BddAbove (range fun τ : ProtectedPolicy d D E => τ.expectedReward μ cfg ν v) from
    ⟨1,by rintro _ ⟨τ,rfl⟩; exact (τ.expectedReward_bounds cfg ν hv).2⟩) (mem_range_self π)

theorem protectedStrategyValue_nonneg [IsProbabilityMeasure μ] (cfg : Ω → Configuration d) (he : Dᶜ.Nonempty)
    (ν : Measure E) [IsProbabilityMeasure ν] {v : QueryHistory d n → ℝ} (hv : ∀ h, v h ∈ Icc 0 1) :
    0 ≤ protectedStrategyValue μ cfg D ν v := by
  obtain ⟨π⟩ := exists_protectedPolicy (E := E) he
  exact (π.expectedReward_bounds cfg ν hv).1.trans (expectedReward_le_strategyValue π cfg ν hv)

private theorem payoff_integrable {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    {f : X → ℝ} (mf : AEMeasurable f ρ) (hf : ∀ x, f x ∈ Icc 0 1) : Integrable f ρ :=
  (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs,abs_of_nonneg (hf x).1] using (hf x).2)

/-- After any local strategy prefix, one can realize the Bellman
reward in expectation to within any prescribed positive error. -/
theorem ProtectedPolicy.nearOptimal_reward_extension (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : IsOpen D) (hb : Bornology.IsBounded D) (he : Dᶜ.Nonempty)
    (ν : Measure E) [IsProbabilityMeasure ν] {v : QueryHistory d (n+1) → ℝ}
    (mv : analyticHistoryReward v) (hv : ∀ h, v h ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ProtectedPolicy d D E, (∀ e q k, k ≤ n → τ.history e q k = π.history e q k) ∧
      π.expectedReward μ cfg ν (historyBellman μ cfg D v) ≤ τ.expectedReward μ cfg ν v + ε := by
  let := hp.isProbabilityMeasure
  let := upgradeStandardBorel (QueryHistory d n)
  let M := ν.prod μ
  let H (p : E × Ω) := π.history p.1 (cfg p.2) n
  have mh : Measurable H := (π.measurable_history hD.measurableSet n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd))
  obtain ⟨a,ma,ha,hae⟩ := historyBellman_nearOptimal hp hc hD he mv hv (M.map H) hε
  let τ := π.replaceAction n a ma ha
  have eqH (e : E) (q : Configuration d) {k : ℕ} (hk : k ≤ n) : τ.history e q k = π.history e q k :=
    π.replaceAction_history n a ma ha e q hk
  refine ⟨τ,fun e q _ hk => eqH e q hk,?_⟩
  let V := historyBellman μ cfg D v
  let A (p : E × Ω) := (H p,a (H p))
  let Q := nextQueryReward μ cfg D v
  have mA : Measurable A := mh.prodMk (ma.comp mh)
  have mQ : AEMeasurable Q (M.map A) := aemeasurable_of_analytic_superlevels _ (nextQueryReward_analytic_superlevels hp hc hD mv hv)
  have qi : Integrable (fun p => Q (A p)) M := payoff_integrable M
    (mQ.comp_aemeasurable mA.aemeasurable) (fun p => nextQueryReward_bounds μ cfg D hv (A p))
  have vi : Integrable (fun p => V (H p)) M := payoff_integrable M
    (((historyBellman_analytic hp hc hD he mv hv).aemeasurable (M.map H)).comp_aemeasurable mh.aemeasurable)
    (fun p => historyBellman_bounds cfg he hv (H p))
  have hi := integral_mono_ae vi (qi.add (integrable_const ε))
    ((ae_of_ae_map mh.aemeasurable hae).mono fun _ h => h.le)
  change (∫ p, V (H p) ∂M) ≤ ∫ p, Q (A p) + ε ∂M at hi
  rw [integral_add qi (integrable_const ε),integral_const,probReal_univ,one_smul] at hi
  have ht (e : E) (q : Configuration d) := eqH e q (le_refl n)
  have hact (s : E × QueryHistory d n) : τ.action n s = a s.2 := by simp [τ,ProtectedPolicy.replaceAction]
  unfold ProtectedPolicy.expectedReward
  rw [τ.next_query_reward_integral hp hc hD.measurableSet hb ν v (fun ρ _ => mv.aemeasurable ρ) hv]
  simpa only [ht,hact] using hi

/-- The local supremum of expected Bellman rewards is bounded by the
supremum of the next payoffs over full admissible local policies. -/
theorem protectedStrategyValue_bellman_le (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (he : Dᶜ.Nonempty)
    (ν : Measure E) [IsProbabilityMeasure ν] {v : QueryHistory d (n+1) → ℝ}
    (mv : analyticHistoryReward v) (hv : ∀ h, v h ∈ Icc 0 1) :
    protectedStrategyValue μ cfg D ν (historyBellman μ cfg D v) ≤ protectedStrategyValue μ cfg D ν v := by
  let := hp.isProbabilityMeasure
  let := exists_protectedPolicy (E := E) he
  apply csSup_le (range_nonempty _)
  rintro _ ⟨π,rfl⟩
  by_contra! h
  obtain ⟨τ,_,hτ⟩ := π.nearOptimal_reward_extension hp hc hD hb he ν mv hv
    (half_pos (sub_pos.mpr h))
  have ht := expectedReward_le_strategyValue (μ := μ) τ cfg ν hv
  linarith

end Capacity.Paper62
