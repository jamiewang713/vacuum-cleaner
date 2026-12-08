import Paper62.ProtectedStrategyValue

/-! Proposition 3.1 for all finite horizons, with local suprema over
full nonanticipating policies. The independent seed source in a local
game may be chosen separately from the global source. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical

namespace Capacity.Paper62

theorem exterior_nonempty_of_bounded {d : ℕ} (hd : 0 < d) {D : Set (Space d)}
    (hb : Bornology.IsBounded D) : Dᶜ.Nonempty := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  by_contra! h
  have he : D = univ := by simpa using congrArg compl h
  exact NormedSpace.unbounded_univ ℝ (Space d) (he ▸ hb)

variable {d : ℕ} {Ω E F ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F] [DecidableEq ι]
variable {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem protected_finite_reward_product (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (I : Finset ι) (D : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i)) (hb : ∀ i, Bornology.IsBounded (D i))
    (hdj : (I : Set ι).PairwiseDisjoint D) (π : ProtectedPolicy d (⋃ i ∈ I, D i) E)
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Measure F) [IsProbabilityMeasure η] (n : ℕ)
    (v : ι → QueryHistory d n → ℝ) (mv : ∀ i, analyticHistoryReward (v i)) (hv : ∀ i h, v i h ∈ Icc 0 1) :
    (∫ p : E × Ω, ∏ i ∈ I, v i (projectedHistory (D i) (π.history p.1 (cfg p.2) n)) ∂ν.prod μ) ≤
      ∏ i ∈ I, protectedStrategyValue μ cfg (D i) η (v i) := by
  let := hp.isProbabilityMeasure
  have he (i : ι) := exterior_nonempty_of_bounded hd (hb i)
  induction n with
  | zero =>
    let h : QueryHistory d 0 := Fin.elim0
    have uniq (x : QueryHistory d 0) : x = h := Subsingleton.elim ..
    have localPay (i : ι) (τ : ProtectedPolicy d (D i) F) : τ.expectedReward μ cfg η (v i) = v i h := by
      change (∫ _ : F × Ω, v i h ∂η.prod μ) = v i h
      simp
    have globalPay : (∫ p : E × Ω, ∏ i ∈ I, v i (projectedHistory (D i) (π.history p.1 (cfg p.2) 0)) ∂ν.prod μ)
        = ∏ i ∈ I, v i h := by
      simp_rw [show ∀ i (p : E × Ω), projectedHistory (D i) (π.history p.1 (cfg p.2) 0) = h from fun _ _ => uniq _]
      simp
    rw [globalPay]
    apply Finset.prod_le_prod (fun i _ => (hv i h).1)
    intro i _
    obtain ⟨τ⟩ := exists_protectedPolicy (E := F) (he i)
    exact (localPay i τ).symm.le.trans (expectedReward_le_strategyValue τ cfg η (hv i))
  | succ n ih =>
    let u (i : ι) := historyBellman μ cfg (D i) (v i)
    have mu (i : ι) : analyticHistoryReward (u i) := historyBellman_analytic hp hc (hD i) (he i) (mv i) (hv i)
    have hu (i : ι) (h : QueryHistory d n) : u i h ∈ Icc 0 1 := historyBellman_bounds cfg (he i) (hv i) h
    apply (π.expected_projected_history_product hp hc hd I D hD hb hdj ν v u
      (fun i ρ _ => (mv i).aemeasurable ρ) (fun i ρ _ => (mu i).aemeasurable ρ) hv hu (fun _ _ _ => le_rfl)).trans
    exact (ih u mu hu).trans (Finset.prod_le_prod (fun i _ => protectedStrategyValue_nonneg cfg (he i) η (hu i))
      (fun i _ => protectedStrategyValue_bellman_le hp hc (hD i) (hb i) (he i) η (mv i) (hv i)))

def localEventSupremum {n : ℕ} (μ : Measure Ω) (cfg : Ω → Configuration d) (D : Set (Space d))
    (η : Measure F) (A : Set (QueryHistory d n)) : ℝ :=
  sSup (range fun τ : ProtectedPolicy d D F => (η.prod μ).real {p : F × Ω | τ.history p.1 (cfg p.2) n ∈ A})

/-- Proposition 3.1 at every finite horizon. The supremum on the
right is over probabilities achieved on the original Poisson cloud
by admissible single-region controllers. Both seed laws are arbitrary. -/
theorem protected_finite_query_product (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (I : Finset ι) (D : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i)) (hb : ∀ i, Bornology.IsBounded (D i))
    (hdj : (I : Set ι).PairwiseDisjoint D) (π : ProtectedPolicy d (⋃ i ∈ I, D i) E)
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Measure F) [IsProbabilityMeasure η] (n : ℕ)
    (A : ι → Set (QueryHistory d n)) (mA : ∀ i, MeasurableSet (A i)) :
    (ν.prod μ).real {p : E × Ω | ∀ i ∈ I, projectedHistory (D i) (π.history p.1 (cfg p.2) n) ∈ A i} ≤
      ∏ i ∈ I, localEventSupremum μ cfg (D i) η (A i) := by
  let v (i : ι) := (A i).indicator (fun _ => (1:ℝ))
  let H (p : E × Ω) := π.history p.1 (cfg p.2) n
  let S := {p : E × Ω | ∀ i ∈ I, projectedHistory (D i) (H p) ∈ A i}
  have mH : Measurable H := (π.measurable_history (I.measurableSet_biUnion fun i _ => (hD i).measurableSet) n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd))
  have mS : MeasurableSet S := by
    simp only [S,ofPred_forall]
    exact I.measurableSet_biInter fun i _ => (mA i).preimage ((measurable_projectedHistory (hD i).measurableSet).comp mH)
  have mv (i : ι) : Measurable (v i) := measurable_const.indicator (mA i)
  have hv (i : ι) (h : QueryHistory d n) : v i h ∈ Icc 0 1 := by by_cases hh : h ∈ A i <;> simp [v,hh]
  have prod (p : E × Ω) : ∏ i ∈ I, v i (projectedHistory (D i) (H p)) = S.indicator (fun _ => (1:ℝ)) p := by
    simp [v,S,indicator,Finset.prod_boole]
  have globalPay : (∫ p, ∏ i ∈ I, v i (projectedHistory (D i) (H p)) ∂ν.prod μ) = (ν.prod μ).real S := by
    simp_rw [prod]
    exact integral_indicator_one mS
  apply globalPay.symm.le.trans ((protected_finite_reward_product hp hc hd I D hD hb hdj π ν η n v
    (fun i => Measurable.analyticHistoryReward (mv i)) hv).trans_eq ?_)
  apply Finset.prod_congr rfl
  intro i _
  unfold protectedStrategyValue localEventSupremum
  congr 1
  apply congrArg range
  funext τ
  let X (p : F × Ω) := τ.history p.1 (cfg p.2) n
  have mx : Measurable X := (τ.measurable_history (hD i).measurableSet n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd))
  change (∫ p, (A i).indicator (fun _ => (1:ℝ)) (X p) ∂η.prod μ) = _
  have ex (p : F × Ω) : (A i).indicator (fun _ => (1:ℝ)) (X p) =
      (X ⁻¹' A i).indicator (fun _ => (1:ℝ)) p := by simp [indicator]
  simp_rw [ex]
  exact integral_indicator_one ((mA i).preimage mx)

end Capacity.Paper62
