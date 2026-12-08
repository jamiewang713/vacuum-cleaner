import Capacity.FiniteComparisonLaw
import Capacity.OneStepPoissonCoupling

/-! A finite quantitative Poisson/reference coupling. The error charges every
disagreement and every jump reaching the radius cap. It is useful for a finite
large-dimensional bootstrap, not an unrestricted-time concatenation estimate. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

def cappedPath {d : ℕ} (n : ℕ) (ρ : ℝ) : Set (Path d) :=
  {v | ∀ i : ℕ, i < n → dist (v i) (v (i + 1)) ≤ ρ}

def comparisonBad {d : ℕ} (n : ℕ) (ρ : ℝ) : Set (Path d × Path d) :=
  {p | (∃ k : ℕ, k ≤ n ∧ p.1 k ≠ p.2 k) ∨
    ∃ i : ℕ, i < n ∧ ρ ≤ dist (p.1 i) (p.1 (i + 1))}

def comparisonLocalFailure {d : ℕ} (n : ℕ) (ρ : ℝ) : Set (Path d × Configuration d) :=
  {p | prefixNextPoint n p ≠ greedyPath p.2.1 (p.1 n) 1 ∨
    ρ ≤ dist (p.1 n) (greedyPath p.2.1 (p.1 n) 1)}

def cappedComparisonFailure {d : ℕ} (n : ℕ) (ρ : ℝ) : Set (Path d × Configuration d) :=
  {p | p.1 ∈ cappedPath n ρ ∧ p ∈ comparisonLocalFailure n ρ}

/-- The charged event equivalently includes large reference jumps: when the
paths agree through n, their first n jump lengths are identical. -/
theorem comparisonBad_reference_iff {d : ℕ} (n : ℕ) (ρ : ℝ) (p : Path d × Path d) :
    p ∈ comparisonBad n ρ ↔
      (∃ k : ℕ, k ≤ n ∧ p.1 k ≠ p.2 k) ∨
        ∃ i : ℕ, i < n ∧ ρ ≤ dist (p.2 i) (p.2 (i + 1)) := by
  by_cases h : ∃ k : ℕ, k ≤ n ∧ p.1 k ≠ p.2 k
  · exact ⟨fun _ => Or.inl h, fun _ => Or.inl h⟩
  · have heq (k : ℕ) (hk : k ≤ n) : p.1 k = p.2 k :=
      not_not.mp (fun hne => h ⟨k, hk, hne⟩)
    simp only [comparisonBad, mem_ofPred_eq, h, false_or]
    apply exists_congr
    intro i
    by_cases hi : i < n
    · simp only [hi, true_and, heq i (by omega), heq (i + 1) (by omega)]
    · simp only [hi, false_and]

theorem measurableSet_cappedPath {d : ℕ} (n : ℕ) (ρ : ℝ) :
    MeasurableSet (cappedPath (d := d) n ρ) := by
  unfold cappedPath
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i : ℕ => MeasurableSet.iInter fun _ : i < n =>
    measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply (i + 1))) measurable_const

theorem measurableSet_comparisonBad {d : ℕ} (n : ℕ) (ρ : ℝ) :
    MeasurableSet (comparisonBad (d := d) n ρ) := by
  unfold comparisonBad
  simp only [Set.ofPred_or, Set.ofPred_exists, Set.ofPred_and]
  apply MeasurableSet.union
  · exact MeasurableSet.iUnion fun k : ℕ =>
      (by simp : MeasurableSet {p : Path d × Path d | k ≤ n}).inter
        (measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
          ((measurable_pi_apply k).comp measurable_snd)).compl
  · exact MeasurableSet.iUnion fun i : ℕ =>
      (by simp : MeasurableSet {p : Path d × Path d | i < n}).inter
        (measurableSet_le measurable_const
          (((measurable_pi_apply i).comp measurable_fst).dist
            ((measurable_pi_apply (i + 1)).comp measurable_fst)))

theorem measurableSet_comparisonLocalFailure {d : ℕ} (n : ℕ) (ρ : ℝ) :
    MeasurableSet (comparisonLocalFailure (d := d) n ρ) := by
  have hu : Measurable (fun p : Path d × Configuration d => p.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  have hf : Measurable (fun p : Path d × Configuration d => greedyPath p.2.1 (p.1 n) 1) :=
    measurable_greedyPath_eval measurable_snd hu 1
  exact (measurableSet_eq_fun (measurable_prefixNextPoint n) hf).compl.union
    (measurableSet_le measurable_const (hu.dist hf))

theorem measurableSet_cappedComparisonFailure {d : ℕ} (n : ℕ) (ρ : ℝ) :
    MeasurableSet (cappedComparisonFailure (d := d) n ρ) :=
  ((measurableSet_cappedPath n ρ).preimage measurable_fst).inter
    (measurableSet_comparisonLocalFailure n ρ)

theorem comparisonBad_step_subset {d : ℕ} (n : ℕ) (ρ : ℝ) :
    (finiteComparisonStep n) ⁻¹' comparisonBad (n + 1) ρ ⊆
      {p : (Path d × Path d) × Configuration d | p.1 ∈ comparisonBad n ρ} ∪
        {p | (p.1.1, p.2) ∈ cappedComparisonFailure n ρ} := by
  intro p hp
  by_cases hold : p.1 ∈ comparisonBad n ρ
  · exact Or.inl hold
  · right
    have hagree (k : ℕ) (hk : k ≤ n) : p.1.1 k = p.1.2 k :=
      not_not.mp (fun h => hold (Or.inl ⟨k, hk, h⟩))
    have hcap (i : ℕ) (hi : i < n) : dist (p.1.1 i) (p.1.1 (i + 1)) < ρ :=
      lt_of_not_ge (fun h => hold (Or.inr ⟨i, hi, h⟩))
    refine ⟨fun i hi => (hcap i hi).le, ?_⟩
    by_contra hf
    have heq : prefixNextPoint n (p.1.1, p.2) = greedyPath p.2.1 (p.1.1 n) 1 :=
      not_not.mp (fun h => hf (Or.inl h))
    have hsmall : dist (p.1.1 n) (greedyPath p.2.1 (p.1.1 n) 1) < ρ :=
      lt_of_not_ge (fun h => hf (Or.inr h))
    have hnew : p.1.2 n + (greedyPath p.2.1 (p.1.1 n) 1 - p.1.1 n) =
        prefixNextPoint n (p.1.1, p.2) := by
      rw [← hagree n le_rfl, heq]
      abel
    change (∃ k : ℕ, k ≤ n + 1 ∧ (finiteComparisonStep n p).1 k ≠
      (finiteComparisonStep n p).2 k) ∨
        ∃ i : ℕ, i < n + 1 ∧ ρ ≤ dist ((finiteComparisonStep n p).1 i)
          ((finiteComparisonStep n p).1 (i + 1)) at hp
    rcases hp with ⟨k, hk, hne⟩ | ⟨i, hi, hlarge⟩
    · apply hne
      by_cases hkn : k ≤ n
      · simpa only [finiteComparisonStep, appendFrozen, if_pos hkn] using hagree k hkn
      · simp only [finiteComparisonStep, appendFrozen, if_neg hkn, hnew]
    · by_cases hin : i < n
      · have hh : dist (p.1.1 i) (p.1.1 (i + 1)) < ρ := hcap i hin
        simp only [finiteComparisonStep, appendFrozen,
          if_pos (show i ≤ n by omega), if_pos (show i + 1 ≤ n by omega)] at hlarge
        exact (not_le_of_gt hh) hlarge
      · have hieq : i = n := by omega
        subst i
        simp only [finiteComparisonStep, appendFrozen, if_pos le_rfl,
          if_neg (show ¬n + 1 ≤ n by omega), heq] at hlarge
        exact (not_le_of_gt hsmall) hlarge

def comparisonStepError (d n : ℕ) (ρ : ℝ) : ℝ≥0∞ :=
  n * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)) +
    ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal))

def finiteComparisonError (d n : ℕ) (ρ : ℝ) : ℝ≥0∞ :=
  n.choose 2 * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)) +
    n * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal))

/-- The one-step error integrated against the actual revealed history. The
radius cap is enforced as an event, not assumed as a property of the model. -/
theorem UnitPoissonCountLaw.capped_prefix_failure_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (μ.prod μ) {p : Ω × Ω |
      (greedyPrefix start n (config p.1), config p.2) ∈ cappedComparisonFailure n ρ} ≤
        comparisonStepError d n ρ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hv : Measurable (fun ω => greedyPrefix start n (config ω)) :=
    (measurable_greedyPrefix start n).comp hc
  have hm : Measurable (fun p : Ω × Ω =>
      (greedyPrefix start n (config p.1), config p.2)) :=
    (hv.comp measurable_fst).prodMk (hc.comp measurable_snd)
  have hE : MeasurableSet {p : Ω × Ω |
      (greedyPrefix start n (config p.1), config p.2) ∈ cappedComparisonFailure n ρ} :=
    (measurableSet_cappedComparisonFailure n ρ).preimage hm
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ _ω, comparisonStepError d n ρ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hProcess.ae_infinite hd] with ω hi
      by_cases hcap : greedyPrefix start n (config ω) ∈ cappedPath n ρ
      · have hfull : ∀ i < n, dist (greedyPath (config ω).1 start i)
            (greedyPath (config ω).1 start (i + 1)) ≤ ρ := by
          intro i hin
          have h := hcap i hin
          simpa only [greedyPrefix, min_eq_left (show i ≤ n by omega),
            min_eq_left (show i + 1 ≤ n by omega)] using h
        have hb := hProcess.greedy_history_one_step_failure_le hd (config ω).2 hi start n hρ hfull
        have hh : pathHistory (greedyPrefix start n (config ω)) n =
            sweptHistory (config ω).1 start n :=
          (pathHistory_frozen (greedyPath (config ω).1 start) n).trans
            (pathHistory_greedyPath (config ω).1 start n)
        simpa only [preimage_ofPred_eq, cappedComparisonFailure, mem_ofPred_eq,
          hcap, true_and, comparisonLocalFailure, prefixNextPoint, pathExteriorConfiguration,
          hh, greedyPrefix, min_self, comparisonStepError, restrictConfiguration,
          Set.sdiff_eq] using hb
      · simp [cappedComparisonFailure, hcap]
    _ = _ := by simp

/-- Transfer the one-step bound through the already proved actual marginal.
The comparison state may correlate both paths in any way produced by the sampler. -/
theorem UnitPoissonCountLaw.finiteComparisonLaw_new_failure_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((finiteComparisonLaw μ config start n).prod μ)
      {p : (Path d × Path d) × Ω | (p.1.1, config p.2) ∈ cappedComparisonFailure n ρ} ≤
        comparisonStepError d n ρ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have := finiteComparisonLaw_probability μ hc start n
  let E : Set (Path d × Ω) := {p | (p.1, config p.2) ∈ cappedComparisonFailure n ρ}
  have hE : MeasurableSet E := (measurableSet_cappedComparisonFailure n ρ).preimage
    (measurable_fst.prodMk (hc.comp measurable_snd))
  let proj := Prod.map (Prod.fst : Path d × Path d → Path d) (id : Ω → Ω)
  have hproj : Measurable proj := measurable_fst.prodMap measurable_id
  have hproject : ((finiteComparisonLaw μ config start n).prod μ).map proj =
      (μ.map (fun ω => greedyPrefix start n (config ω))).prod μ := by
    rw [← Measure.map_prod_map (finiteComparisonLaw μ config start n) μ
      measurable_fst measurable_id, Measure.map_id,
      hProcess.finiteComparisonLaw_actual_law hc hd start n]
  have hv : Measurable (fun ω => greedyPrefix start n (config ω)) :=
    (measurable_greedyPrefix start n).comp hc
  have hprod := Measure.map_prod_map μ μ hv measurable_id
  rw [Measure.map_id] at hprod
  change ((finiteComparisonLaw μ config start n).prod μ) (proj ⁻¹' E) ≤ _
  rw [← Measure.map_apply hproj hE, hproject, hprod,
    Measure.map_apply (hv.prodMap measurable_id) hE]
  exact hProcess.capped_prefix_failure_le hc hd start n hρ

theorem UnitPoissonCountLaw.finiteComparisonLaw_bad_succ_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    finiteComparisonLaw μ config start (n + 1) (comparisonBad (n + 1) ρ) ≤
      finiteComparisonLaw μ config start n (comparisonBad n ρ) + comparisonStepError d n ρ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have := finiteComparisonLaw_probability μ hc start n
  let A : Set ((Path d × Path d) × Ω) := {p | p.1 ∈ comparisonBad n ρ}
  let B : Set ((Path d × Path d) × Ω) :=
    {p | (p.1.1, config p.2) ∈ cappedComparisonFailure n ρ}
  have hsub : (fun p : (Path d × Path d) × Ω => finiteComparisonStep n (p.1, config p.2)) ⁻¹'
      comparisonBad (n + 1) ρ ⊆ A ∪ B := by
    intro p hp
    exact comparisonBad_step_subset n ρ hp
  have hA : ((finiteComparisonLaw μ config start n).prod μ) A =
      finiteComparisonLaw μ config start n (comparisonBad n ρ) := by
    change ((finiteComparisonLaw μ config start n).prod μ) (Prod.fst ⁻¹' comparisonBad n ρ) = _
    rw [← Measure.map_apply measurable_fst (measurableSet_comparisonBad n ρ),
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [finiteComparisonLaw, Measure.map_apply (measurable_finiteComparisonSample hc n)
    (measurableSet_comparisonBad (n + 1) ρ)]
  exact (measure_mono hsub).trans ((measure_union_le A B).trans (by
    rw [hA]
    exact add_le_add le_rfl (hProcess.finiteComparisonLaw_new_failure_le hc hd start n hρ)))

theorem finiteComparisonError_succ (d n : ℕ) (ρ : ℝ) :
    finiteComparisonError d n ρ + comparisonStepError d n ρ =
      finiteComparisonError d (n + 1) ρ := by
  simp only [finiteComparisonError, comparisonStepError, Nat.choose_succ_succ,
    Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  ring

/-- Full finite comparison bound, derived solely from the original Poisson
count laws. Both marginal path laws are proved in `FiniteComparisonLaw`.
The bad event includes every capped-radius violation, so none is silently assumed away. -/
theorem UnitPoissonCountLaw.finiteComparisonLaw_bad_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    finiteComparisonLaw μ config start n (comparisonBad n ρ) ≤ finiteComparisonError d n ρ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  induction n with
  | zero => simp [finiteComparisonLaw, comparisonBad, finiteComparisonError]
  | succ n ih =>
      exact (hProcess.finiteComparisonLaw_bad_succ_le hc hd start n hρ).trans
        ((add_le_add ih le_rfl).trans_eq (finiteComparisonError_succ d n ρ))

end Capacity
