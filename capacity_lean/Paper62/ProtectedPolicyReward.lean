import Paper62.ProtectedHistoryReward
import Paper62.ProtectedTerminalExtension

/-! Integration of the fixed-past product inequality along a global
controller on its original, fixed Poisson cloud. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d n : ℕ} {D : Set (Space d)} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} {cfg : Ω → Configuration d}

private def freshNextHistory (π : ProtectedPolicy d D E) (cfg : Ω → Configuration d)
    (n : ℕ) (p : (E × QueryHistory d n) × Ω) : QueryHistory d (n+1) :=
  Fin.snoc p.1.2 (π.observe n p.1.1 p.1.2 (cfg p.2))

private theorem measurable_freshNextHistory (π : ProtectedPolicy d D E) (hc : Measurable cfg)
    (hD : MeasurableSet D) (n : ℕ) : Measurable (freshNextHistory π cfg n) := by
  let Z := E × QueryHistory d n
  let F (p : Z × Ω) : Z × Configuration d := (p.1,cfg p.2)
  have mF : Measurable F := measurable_fst.prodMk (hc.comp measurable_snd)
  have mo := (π.measurable_observe hD n).comp mF
  exact measurable_snoc_history (h := fun p : Z × Ω => p.1.2) measurable_fst.snd mo

/-- Expectation of any bounded universally measurable next-history payoff
on the original play, obtained by integrating the independent-cloud
query law at the observed past and already selected action. -/
theorem next_query_reward_integral (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (v : QueryHistory d (n+1) → ℝ)
    (mv : ∀ (ρ : Measure (QueryHistory d (n+1))), IsProbabilityMeasure ρ → AEMeasurable v ρ)
    (hv : ∀ x, v x ∈ Icc 0 1) :
    let H (k : ℕ) (p : E × Ω) := π.history p.1 (cfg p.2) k
    (∫ p, v (H (n+1) p) ∂ν.prod μ) =
      ∫ p : E × Ω, nextQueryReward μ cfg D v (H n p,π.action n (p.1,H n p)) ∂ν.prod μ := by
  intro H
  let := hp.isProbabilityMeasure
  let M := ν.prod μ
  let Z := E × QueryHistory d n
  let S (p : E × Ω) : Z := (p.1,H n p)
  have mh (k : ℕ) : Measurable (H k) := (π.measurable_history hD k).comp (measurable_fst.prodMk (hc.comp measurable_snd))
  have ms : Measurable S := measurable_fst.prodMk (mh n)
  let ρ := M.map S
  let _ : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map ms.aemeasurable
  let Y := freshNextHistory π cfg n
  have my : Measurable Y := measurable_freshNextHistory π hc hD n
  have heq : M.map (H (n+1)) = (ρ.prod μ).map Y := by
    ext1 B mB
    let T (p : Z × QueryOutcome d) : QueryHistory d (n+1) :=
      Fin.snoc p.1.2 (queryRecord (π.action n p.1).1 (π.action n p.1).2 p.2)
    have ma : Measurable (fun p : Z × QueryOutcome d => π.action n p.1) :=
      (π.measurable_action n).comp measurable_fst
    have mt : Measurable T := measurable_snoc_history measurable_fst.snd
      (ProtectedQuery.measurable_record ma.fst ma.snd measurable_snd)
    rw [Measure.map_apply (mh _) mB,Measure.map_apply my mB,Measure.prod_apply (mB.preimage my)]
    have law := π.next_query_event_integral hp hc hD hb ν n (mB.preimage mt)
    exact law
  have m₁ := mv _ (Measure.isProbabilityMeasure_map (mh (n+1)).aemeasurable (μ := M))
  have m₂ := mv _ (Measure.isProbabilityMeasure_map my.aemeasurable (μ := ρ.prod μ))
  have mab := (m₂.comp_aemeasurable my.aemeasurable).aestronglyMeasurable
  have integr : Integrable (fun p => v (Y p)) (ρ.prod μ) :=
    (integrable_const (1:ℝ)).mono' mab (Filter.Eventually.of_forall fun p => by
      simpa [Real.norm_eq_abs,abs_of_nonneg (hv _).1] using (hv (Y p)).2)
  calc
    _ = ∫ x, v x ∂M.map (H (n+1)) := (integral_map (mh _).aemeasurable m₁.aestronglyMeasurable).symm
    _ = ∫ x, v x ∂(ρ.prod μ).map Y := congrArg (fun m => ∫ x, v x ∂m) heq
    _ = ∫ p, v (Y p) ∂ρ.prod μ := integral_map my.aemeasurable m₂.aestronglyMeasurable
    _ = ∫ s : Z, (∫ ω, v (Y (s,ω)) ∂μ) ∂ρ := integral_prod _ integr
    _ = _ := integral_map ms.aemeasurable mab.integral_prod_right'

/-- A single step of the global expectation inequality. An upper
bound on the local Bellman values propagates back through the actual
adaptive history. Both the seed and the previously explored cloud may
influence the next action. -/
theorem expected_projected_history_product {ι : Type*} [DecidableEq ι]
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (I : Finset ι) (D : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i)) (hb : ∀ i, Bornology.IsBounded (D i))
    (hdj : (I : Set ι).PairwiseDisjoint D) (π : ProtectedPolicy d (⋃ j ∈ I, D j) E)
    (ν : Measure E) [IsProbabilityMeasure ν] (v : ι → QueryHistory d (n+1) → ℝ) (u : ι → QueryHistory d n → ℝ)
    (mv : ∀ i (ρ : Measure (QueryHistory d (n+1))), IsProbabilityMeasure ρ → AEMeasurable (v i) ρ)
    (mu : ∀ i (ρ : Measure (QueryHistory d n)), IsProbabilityMeasure ρ → AEMeasurable (u i) ρ)
    (hv : ∀ i x, v i x ∈ Icc 0 1) (hu : ∀ i x, u i x ∈ Icc 0 1)
    (huv : ∀ i ∈ I, ∀ h, continuationValue (admissibleQueryAction (D i) n)
      (nextQueryReward μ cfg (D i) (v i)) h ≤ u i h) :
    let H (k : ℕ) (p : E × Ω) := π.history p.1 (cfg p.2) k
    (∫ p, ∏ i ∈ I, v i (projectedHistory (D i) (H (n+1) p)) ∂ν.prod μ) ≤
      ∫ p, ∏ i ∈ I, u i (projectedHistory (D i) (H n p)) ∂ν.prod μ := by
  intro H
  let := hp.isProbabilityMeasure
  let M := ν.prod μ
  let W := ⋃ i ∈ I, D i
  let V (h : QueryHistory d (n+1)) := ∏ i ∈ I, v i (projectedHistory (D i) h)
  have mw : MeasurableSet W := I.measurableSet_biUnion fun i _ => (hD i).measurableSet
  have bw : Bornology.IsBounded W := (Bornology.isBounded_biUnion_finset I).mpr fun i _ => hb i
  have mV (ρ : Measure (QueryHistory d (n+1))) (hr : IsProbabilityMeasure ρ) : AEMeasurable V ρ :=
    I.aemeasurable_fun_prod fun i _ => (mv i _ (Measure.isProbabilityMeasure_map
      (measurable_projectedHistory (hD i).measurableSet).aemeasurable)).comp_aemeasurable
        (measurable_projectedHistory (hD i).measurableSet).aemeasurable
  have bV (h : QueryHistory d (n+1)) : V h ∈ Icc 0 1 := ⟨Finset.prod_nonneg fun i _ => (hv i _).1,
    Finset.prod_le_one (fun i _ => (hv i _).1) (fun i _ => (hv i _).2)⟩
  let X (i : ι) (p : E × Ω) := projectedHistory (D i) (H n p)
  have mx (i : ι) : Measurable (X i) := (measurable_projectedHistory (hD i).measurableSet).comp
    ((π.measurable_history mw n).comp (measurable_fst.prodMk (hc.comp measurable_snd)))
  let U (p : E × Ω) := ∏ i ∈ I, u i (X i p)
  have mU : AEMeasurable U M := I.aemeasurable_fun_prod fun i _ =>
    (mu i _ (Measure.isProbabilityMeasure_map (mx i).aemeasurable)).comp_aemeasurable (mx i).aemeasurable
  have bU (p : E × Ω) : U p ∈ Icc 0 1 := ⟨Finset.prod_nonneg fun i _ => (hu i _).1,
    Finset.prod_le_one (fun i _ => (hu i _).1) (fun i _ => (hu i _).2)⟩
  have integr : Integrable U M := (integrable_const (1:ℝ)).mono' mU.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs,abs_of_nonneg (bU p).1] using (bU p).2)
  apply (π.next_query_reward_integral hp hc mw bw ν V mV bV).le.trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun p =>
    (nextQueryReward_bounds μ cfg W bV (H n p,π.action n (p.1,H n p))).1) integr
  apply Filter.Eventually.of_forall
  intro p
  let a := π.action n (p.1,H n p)
  have ha := π.action_admissible n (p.1,H n p)
  have step := protected_history_reward_product hp hc hd I D hD hb hdj (H n p) a ha v mv hv
  apply step.trans (Finset.prod_le_prod ?_ (fun i hi => huv i hi (X i p)))
  intro i hi
  have sub : D i ⊆ W := fun w hw => mem_iUnion₂.mpr ⟨i,hi,hw⟩
  have hl : (X i p,a) ∈ admissibleQueryAction (D i) n := admissible_projected_action sub ha
  let Q (s : Space d × ℝ≥0) := nextQueryReward μ cfg (D i) (v i) (X i p,s)
  have bd : BddAbove (Q '' {s | (X i p,s) ∈ admissibleQueryAction (D i) n}) :=
    ⟨1,by rintro _ ⟨s,_,rfl⟩; exact (nextQueryReward_bounds μ cfg (D i) (hv i) (X i p,s)).2⟩
  exact (nextQueryReward_bounds μ cfg (D i) (hv i) (X i p,a)).1.trans (le_csSup bd ⟨a,hl,rfl⟩)

end Capacity.Paper62.ProtectedPolicy
