import Capacity.FinitePoissonComparison
import Capacity.TwoStepConcentration

/-! Endpoint marginals and obstacle removal for the actual reference path used
in the finite Poisson coupling. The concentration bound is derived from the
original first-jump law; it is not a new hypothesis on the cleaner. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity

theorem iidReferencePathLaw_eval_prefix {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (start : Space d) {k n : ℕ} (hkn : k ≤ n) :
    (iidReferencePathLaw ν start n).map (fun v => v k) =
      (iidReferencePathLaw ν start k).map (fun v => v k) := by
  induction n with
  | zero =>
      have : k = 0 := by omega
      subst k
      rfl
  | succ n ih =>
      by_cases hk : k ≤ n
      · have := iidReferencePathLaw_probability ν start n
        have heval : Measurable (fun v : Path d => v k) := measurable_pi_apply k
        have hstep : Measurable (fun p : Path d × Space d =>
            appendFrozen n p.1 (p.1 n + p.2)) :=
          ((measurable_appendFrozen n).comp (measurable_fst.prodMk
            (((measurable_pi_apply n).comp measurable_fst).add measurable_snd)))
        rw [iidReferencePathLaw, Measure.map_map heval hstep]
        simp only [Function.comp_def, appendFrozen, if_pos hk]
        have hfst : Measurable (Prod.fst : Path d × Space d → Path d) := measurable_fst
        change Measure.map ((fun v : Path d => v k) ∘ Prod.fst) _ = _
        rw [← Measure.map_map heval hfst, Measure.map_fst_prod]
        simpa using ih hk
      · have : k = n + 1 := by omega
        subst k
        rfl

theorem iidReferencePathLaw_centered_endpoint {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (start : Space d) (n : ℕ) :
    (iidReferencePathLaw ν start n).map (fun v => v n - start) = iidSumLaw ν n := by
  induction n with
  | zero => simp [iidReferencePathLaw, iidSumLaw]
  | succ n ih =>
      have := iidReferencePathLaw_probability ν start n
      have := iidSumLaw_probability ν n
      have hf : Measurable (fun v : Path d => v n - start) :=
        (measurable_pi_apply n).sub measurable_const
      have hprod := Measure.map_prod_map (iidReferencePathLaw ν start n) ν hf measurable_id
      rw [Measure.map_id] at hprod
      have heval : Measurable (fun v : Path d => v (n + 1) - start) := by fun_prop
      have hstep : Measurable (fun p : Path d × Space d =>
          appendFrozen n p.1 (p.1 n + p.2)) :=
        ((measurable_appendFrozen n).comp (measurable_fst.prodMk
          (((measurable_pi_apply n).comp measurable_fst).add measurable_snd)))
      rw [iidReferencePathLaw, Measure.map_map heval hstep]
      simp only [Function.comp_def, appendFrozen, Nat.not_succ_le_self, if_false]
      calc
        _ = (((iidReferencePathLaw ν start n).map (fun v => v n - start)).prod ν).map
            (fun p : Space d × Space d => p.1 + p.2) := by
          rw [hprod, Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]
          congr 1
          funext p
          simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
          abel
        _ = iidSumLaw ν n ∗ ν := by rw [ih]; rfl
        _ = _ := Measure.conv_comm _ _

theorem iidReferencePathLaw_centered_eval {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (start : Space d) {k n : ℕ} (hkn : k ≤ n) :
    (iidReferencePathLaw ν start n).map (fun v => v k - start) = iidSumLaw ν k := by
  have h := congrArg (fun θ : Measure (Space d) => θ.map (fun x => x - start))
    (iidReferencePathLaw_eval_prefix ν start hkn)
  have heval : Measurable (fun v : Path d => v k) := measurable_pi_apply k
  have hsub : Measurable (fun x : Space d => x - start) := by fun_prop
  rw [Measure.map_map hsub heval, Measure.map_map hsub heval] at h
  exact h.trans (iidReferencePathLaw_centered_endpoint ν start k)

/-- The explicit two-step small-set cost, with an arbitrary comparison radius.
For volume(B(0,rho))=d this is the beta_d in the manuscript. -/
def referenceSmallSetError (d : ℕ) (ρ : ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) ^ d * volume (ball (0 : Space d) ρ) +
    (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ)) / 4 +
      2 * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal))

/-- Every time from 2 through the finite horizon has the proved concentration
bound, for the reference marginal appearing in the original-model coupling. -/
theorem UnitPoissonCountLaw.reference_endpoint_small_set_bound {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {F : Set (Space d)} (hF : MeasurableSet F) (hv : volume F ≤ (1 / 4 : ℝ≥0∞)) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) start n {v | v k ∈ F} ≤
      referenceSmallSetError d ρ := by
  have := hProcess.firstJumpLaw_probability
  let E := (fun x : Space d => x + start) ⁻¹' F
  have hE : MeasurableSet E := hF.preimage (by fun_prop)
  have hvol : volume E ≤ (1 / 4 : ℝ≥0∞) := by
    simpa only [E, measure_preimage_add_right] using hv
  have heq : {v : Path d | v k ∈ F} = (fun v => v k - start) ⁻¹' E := by
    ext v
    simp [E]
  have heval : Measurable (fun v : Path d => v k - start) := by fun_prop
  rw [heq, ← Measure.map_apply heval hE,
    iidReferencePathLaw_centered_eval _ start hkn]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact hProcess.iid_sum_small_set_bound hd m hρ hE hvol

def referenceLaterVisit {d : ℕ} (F : Set (Space d)) (n : ℕ) : Set (Path d) :=
  {v | ∃ k, 2 ≤ k ∧ k ≤ n ∧ v k ∈ F}

theorem measurableSet_referenceLaterVisit {d : ℕ} {F : Set (Space d)}
    (hF : MeasurableSet F) (n : ℕ) : MeasurableSet (referenceLaterVisit F n) := by
  unfold referenceLaterVisit
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun k =>
    (by simp : MeasurableSet {v : Path d | 2 ≤ k}).inter
      ((by simp : MeasurableSet {v : Path d | k ≤ n}).inter
        (hF.preimage (measurable_pi_apply k)))

/-- Removing every obstacle visit after the first costs at most (N-1) beta.
The first step remains available for the separate inward-and-avoidance argument. -/
theorem UnitPoissonCountLaw.reference_later_visit_le {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {F : Set (Space d)} (hF : MeasurableSet F)
    (hv : volume F ≤ (1 / 4 : ℝ≥0∞)) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) start n (referenceLaterVisit F n) ≤
      (n - 1 : ℕ) * referenceSmallSetError d ρ := by
  have heq : referenceLaterVisit F n = ⋃ k ∈ Finset.Icc 2 n, {v : Path d | v k ∈ F} := by
    ext v
    simp only [referenceLaterVisit, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_Icc]
    aesop
  rw [heq]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 2 n,
        iidReferencePathLaw (poissonFirstJumpLaw μ config) start n {v | v k ∈ F} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 2 n, referenceSmallSetError d ρ := by
      apply Finset.sum_le_sum
      intro k hk
      exact hProcess.reference_endpoint_small_set_bound hd start
        (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hρ hF hv
    _ = _ := by simp [Nat.card_Icc]

/-- The initial reference event before removing obstacle visits at times 2..N.
The first increment must already avoid F; that requirement is not discarded. -/
def annularSeedCandidate {d : ℕ} (L : ℝ) (F : Set (Space d)) (n : ℕ)
    (depth : ℝ) : Set (Path d) :=
  {v | (∀ k, 1 ≤ k → k ≤ n → v k ∈ ball 0 L) ∧
    v 1 ∉ F ∧ v n ∈ ball 0 (L - depth)}

theorem measurableSet_annularSeedCandidate {d : ℕ} (L depth : ℝ)
    {F : Set (Space d)} (hF : MeasurableSet F) (n : ℕ) :
    MeasurableSet (annularSeedCandidate L F n depth) := by
  unfold annularSeedCandidate
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun k : ℕ => MeasurableSet.iInter fun _ : 1 ≤ k =>
    MeasurableSet.iInter fun _ : k ≤ n =>
      isOpen_ball.measurableSet.preimage (measurable_pi_apply k)).inter
        ((hF.compl.preimage (measurable_pi_apply 1)).inter
          (isOpen_ball.measurableSet.preimage (measurable_pi_apply n)))

/-- All later obstacle visits can be removed at the derived concentration
cost, and the resulting entrance transfers to the actual Poisson cleaner.
The candidate probability is left visible: this theorem does not assert the
inward partial-sum or moment estimates needed to lower-bound it. -/
theorem UnitPoissonCountLaw.annular_seed_candidate_lower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (L depth : ℝ)
    {F : Set (Space d)} (hF : MeasurableSet F) (hv : volume F ≤ (1 / 4 : ℝ≥0∞)) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) start n
        (annularSeedCandidate L F n depth) -
      (n - 1 : ℕ) * referenceSmallSetError d ρ - finiteComparisonError d n ρ ≤
        poissonGreedyLaw μ config start (annularRung L F n depth) := by
  let ν := iidReferencePathLaw (poissonFirstJumpLaw μ config) start n
  have hsub : annularSeedCandidate L F n depth ⊆
      annularRung L F n depth ∪ referenceLaterVisit F n := by
    intro v hv
    by_cases hb : v ∈ referenceLaterVisit F n
    · exact Or.inr hb
    · left
      refine ⟨?_, hv.2.2⟩
      intro k hk hkn
      refine ⟨hv.1 k hk hkn, ?_⟩
      by_cases hk1 : k = 1
      · simpa only [hk1] using hv.2.1
      · intro hvF
        exact hb ⟨k, by omega, hkn, hvF⟩
  have hremove : ν (annularSeedCandidate L F n depth) -
      (n - 1 : ℕ) * referenceSmallSetError d ρ ≤ ν (annularRung L F n depth) := by
    apply tsub_le_iff_right.mpr
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (hProcess.reference_later_visit_le hd start n hρ hF hv)))
  exact (tsub_le_tsub_right hremove (finiteComparisonError d n ρ)).trans
    (hProcess.annular_rung_reference_lower hd start n hρ L depth hF)

end Capacity
