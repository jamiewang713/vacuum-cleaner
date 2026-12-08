import Capacity.PathHistory
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Measurability of the exact cell escape weights as functions of a revealed
prefix. Lower semicontinuity in the history permits the original supremum over
every point of the closed cell. No maximizing-point or regularity assumption on
the family of fresh laws is needed. -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Classical

namespace Capacity

theorem lowerSemicontinuous_measure_of_open_sections {X Ω : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace Ω]
    (μ : Measure Ω) (E : X → Set Ω) (hE : ∀ x, MeasurableSet (E x))
    (hopen : ∀ ω, IsOpen {x | ω ∈ E x}) : LowerSemicontinuous (fun x => μ (E x)) := by
  let f : X → Ω → ℝ≥0∞ := fun x => (E x).indicator 1
  have hf (x : X) : Measurable (f x) := measurable_const.indicator (hE x)
  have hsc (ω : Ω) : LowerSemicontinuous (fun x => f x ω) := by
    exact (hopen ω).lowerSemicontinuous_indicator (show (0 : ℝ≥0∞) ≤ 1 from zero_le_one)
  have hint (x : X) : (∫⁻ ω, f x ω ∂μ) = μ (E x) := lintegral_indicator_one (hE x)
  have h : LowerSemicontinuous (fun x => ∫⁻ ω, f x ω ∂μ) := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro x
    exact (lintegral_mono (fun ω => (hsc ω).le_liminf x)).trans
      (lintegral_liminf_le hf)
  simpa only [hint] using h

theorem isOpen_forall_nat_le_real {X : Type*} [TopologicalSpace X]
    (H : ℝ) (E : ℕ → Set X) (hE : ∀ n, IsOpen (E n)) :
    IsOpen {x | ∀ n : ℕ, (n : ℝ) ≤ H → x ∈ E n} := by
  have hfin : {n : ℕ | (n : ℝ) ≤ H}.Finite := by
    apply (Finset.range (⌈H⌉₊ + 1)).finite_toSet.subset
    intro n hn
    have hle : n ≤ ⌈H⌉₊ := by exact_mod_cast hn.trans (Nat.le_ceil H)
    exact Finset.mem_range.mpr (by omega)
  convert hfin.isOpen_biInter (fun n _ => hE n) using 1
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]

namespace Parameters

theorem measurableSet_escapeEvent {d : ℕ} (p : Parameters d)
    {E : Set (Space d)} (hE : MeasurableSet E) : MeasurableSet (p.escapeEvent E) := by
  simp only [escapeEvent, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter (fun _ : 1 ≤ n =>
    MeasurableSet.iInter (fun _ : (n : ℝ) ≤ 2 * p.R ^ 2 =>
      (hE.preimage (measurable_pi_apply n)).compl)))).inter ?_
  refine (MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter
    (fun _ : p.r ^ 2 / 2 ≤ (n : ℝ) => MeasurableSet.iInter
      (fun _ : (n : ℝ) ≤ 3 * p.R ^ 2 =>
        measurableSet_lt measurable_const (continuous_infEDist.measurable.comp
          (measurable_pi_apply n)))))).inter ?_
  exact (MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter
    (fun _ : 40 * p.r ^ 2 ≤ (n : ℝ) => MeasurableSet.iInter
      (fun _ : (n : ℝ) ≤ 2 * p.R ^ 2 =>
        (measurableSet_ball.preimage (measurable_pi_apply n)).compl)))).inter
    (MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter
      (fun _ : p.R ^ 2 ≤ (n : ℝ) => MeasurableSet.iInter
        (fun _ : (n : ℝ) ≤ 2 * p.R ^ 2 =>
          measurableSet_ball.preimage (measurable_pi_apply n)))))

theorem isOpen_avoid_pathHistory_section {d : ℕ} (p : Parameters d)
    (n : ℕ) (w : Path d) : IsOpen {v : Path d | ∀ j : ℕ, (j : ℝ) ≤ 2 * p.R ^ 2 →
      1 ≤ j → w j ∉ p.obstacle (pathHistory v n)} := by
  have hdist (j : ℕ) : Continuous (fun v : Path d => infEDist (w j) (pathHistory v n)) :=
    (continuous_infEDist_pathHistory n).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : Path d => w j)))
  refine isOpen_forall_nat_le_real (2 * p.R ^ 2)
    (fun j => {v : Path d | 1 ≤ j → w j ∉ p.obstacle (pathHistory v n)}) ?_
  intro j
  by_cases hj : 1 ≤ j
  · simp only [hj, true_implies, obstacle, mem_cthickening_iff, not_le]
    exact isOpen_lt continuous_const (hdist j)
  · simp only [hj, false_implies, Set.ofPred_true, isOpen_univ]

theorem isOpen_clearance_pathHistory_section {d : ℕ} (p : Parameters d)
    (n : ℕ) (w : Path d) : IsOpen {v : Path d | ∀ j : ℕ, (j : ℝ) ≤ 3 * p.R ^ 2 →
      p.r ^ 2 / 2 ≤ (j : ℝ) → ENNReal.ofReal ((j : ℝ) ^ (4 * p.xi)) <
        infEDist (w j) (p.obstacle (pathHistory v n))} := by
  have hobs (j : ℕ) :
      Continuous (fun v : Path d => infEDist (w j) (p.obstacle (pathHistory v n))) := by
    simp only [obstacle, infEDist_cthickening]
    have hc : Continuous (fun v : Path d => infEDist (w j) (pathHistory v n)) :=
      (continuous_infEDist_pathHistory n).comp
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : Path d => w j)))
    exact (ENNReal.continuous_sub_right _).comp hc
  refine isOpen_forall_nat_le_real (3 * p.R ^ 2)
    (fun j => {v : Path d | p.r ^ 2 / 2 ≤ (j : ℝ) →
      ENNReal.ofReal ((j : ℝ) ^ (4 * p.xi)) < infEDist (w j) (p.obstacle (pathHistory v n))}) ?_
  intro j
  by_cases hj : p.r ^ 2 / 2 ≤ (j : ℝ)
  · simp only [hj, true_implies]
    exact isOpen_lt continuous_const (hobs j)
  · simp only [hj, false_implies, Set.ofPred_true, isOpen_univ]

theorem isOpen_escapeEvent_pathHistory_section {d : ℕ} (p : Parameters d)
    (n : ℕ) (w : Path d) : IsOpen {v : Path d | w ∈ p.escapeEvent (p.obstacle (pathHistory v n))} := by
  let P := (∀ j : ℕ, 40 * p.r ^ 2 ≤ (j : ℝ) → (j : ℝ) ≤ 2 * p.R ^ 2 →
    w j ∉ p.enlargedBall) ∧ (∀ j : ℕ, p.R ^ 2 ≤ (j : ℝ) → (j : ℝ) ≤ 2 * p.R ^ 2 →
    w j ∈ p.innerBall)
  have hconst : IsOpen {v : Path d | P} := by
    by_cases h : P <;> simp only [h, Set.ofPred_true, Set.ofPred_false, isOpen_univ, isOpen_empty]
  convert (p.isOpen_avoid_pathHistory_section n w).inter
    ((p.isOpen_clearance_pathHistory_section n w).inter hconst) using 1
  ext v
  simp only [escapeEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, P]
  constructor
  · rintro ⟨ha, hc, ho⟩
    exact ⟨fun j hj hk => ha j hk hj, fun j hj hk => hc j hk hj, ho⟩
  · rintro ⟨ha, hc, ho⟩
    exact ⟨fun j hj hk => ha j hk hj, fun j hj hk => hc j hk hj, ho⟩

theorem lowerSemicontinuous_escapeWeight_pathHistory {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (n : ℕ) (k : GridIndex d) :
    LowerSemicontinuous (fun v : Path d => p.escapeWeight law (pathHistory v n) k) := by
  apply lowerSemicontinuous_iSup
  intro z
  apply lowerSemicontinuous_iSup
  intro _
  exact lowerSemicontinuous_measure_of_open_sections (law z)
    (fun v => p.escapeEvent (p.obstacle (pathHistory v n)))
    (fun _ => p.measurableSet_escapeEvent isClosed_cthickening.measurableSet)
    (p.isOpen_escapeEvent_pathHistory_section n)

theorem measurable_escapeWeight_pathHistory {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (n : ℕ) (k : GridIndex d) :
    Measurable (fun v : Path d => p.escapeWeight law (pathHistory v n) k) :=
  (p.lowerSemicontinuous_escapeWeight_pathHistory law n k).measurable

theorem measurableSet_preEscapable_pathHistory {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) (n : ℕ) (k : GridIndex d) :
    MeasurableSet {v : Path d | p.preEscapable law (pathHistory v n) q k} := by
  have hvol : Measurable (fun v : Path d => volume (ball (p.gridCenter k) p.L ∩ pathHistory v n)) := by
    simpa only [inter_comm] using measurable_local_pathHistory_volume n measurableSet_ball
  have hgeom : MeasurableSet {v : Path d | (p.cell k ∩ ball p.x (2 * p.r)).Nonempty} := by
    by_cases h : (p.cell k ∩ ball p.x (2 * p.r)).Nonempty
    · simp only [h, Set.ofPred_true]; exact MeasurableSet.univ
    · simp only [h, Set.ofPred_false]; exact MeasurableSet.empty
  unfold preEscapable
  exact hgeom.inter
    ((measurableSet_le hvol measurable_const).inter
      (measurableSet_le measurable_const (p.measurable_escapeWeight_pathHistory law n k)))

end Parameters
end Capacity
