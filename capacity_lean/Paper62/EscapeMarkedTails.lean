import Paper62.MarkedPlayMaximal
import Paper62.EscapeActive

/-! The two counting exponentials on pages 10–11, including marks cut
off within a query at a radius determined by its observed past. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure Ω} {cfg : Ω → Configuration d} {D : Set (Space d)}

/-- Negative cutoffs count nothing. Cutoffs at least as large as the
controller's search cutoff count the full observed record. -/
def shellTruncatedMark (π : ProtectedPolicy d D E) (mark : QueryMark d E)
    (radius : (n : ℕ) → E × QueryHistory d n → ℝ) : QueryMark d E :=
  fun n s => mark n s ∩ closedBall (π.action n s).1 (radius n s)

theorem measurableSet_shellTruncatedMark (π : ProtectedPolicy d D E) {mark : QueryMark d E}
    {radius : (n : ℕ) → E × QueryHistory d n → ℝ} {n : ℕ}
    (hm : MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1})
    (mr : Measurable (radius n)) :
    MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ π.shellTruncatedMark mark radius n p.1} :=
  hm.inter (measurableSet_le (measurable_snd.dist (((π.measurable_action n).comp measurable_fst).fst))
    (mr.comp measurable_fst))

/-- The volume accounted for in the final partial query is exactly the
new marked volume through the smaller of its two radii. -/
theorem shellTruncatedMark_volume (π : ProtectedPolicy d D E) (mark : QueryMark d E)
    (radius : (n : ℕ) → E × QueryHistory d n → ℝ) {n : ℕ} (s : E × QueryHistory d n) (o : QueryOutcome d) :
    let a := π.action n s
    let b := queryRecord a.1 a.2 o
    (markedIncrement D (π.shellTruncatedMark mark radius) s b).1 =
      volume.real (newlyMarked D mark s ∩ closedBall a.1 (min (radius n s) (b.radius:ℝ))) := by
  intro a b
  have he : b.center = a.1 := by cases o <;> rfl
  apply congrArg volume.real
  change (unseenRegion D s.2 ∩ (mark n s ∩ closedBall a.1 (radius n s))) ∩ closedBall b.center b.radius = _
  ext z
  simp only [he,newlyMarked,mem_inter_iff,mem_closedBall,le_min_iff]
  tauto

theorem shellTruncatedMark_count (π : ProtectedPolicy d D E) (mark : QueryMark d E)
    (radius : (n : ℕ) → E × QueryHistory d n → ℝ) {n : ℕ} (s : E × QueryHistory d n) (w : Space d) :
    let a := π.action n s
    (markedIncrement D (π.shellTruncatedMark mark radius) s (queryRecord a.1 a.2 (.inl w))).2 =
      if w ∈ newlyMarked D mark s ∧ dist w a.1 ≤ radius n s then 1 else 0 := by
  intro a
  simp [markedIncrement,queryMarkedCount,ProtectedQuery.outcome,queryRecord,newlyMarked,shellTruncatedMark,
    indicator,a,and_assoc]

/-- The active-volume and discovery-count excesses each have the exact
one-sided tail on the same policy, at every finite completed index. Both
apply to shells truncated by any measurable radius rule. -/
theorem marked_count_volume_tails (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] {mark : QueryMark d E}
    (hm : ∀ n, MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1})
    {radius : (n : ℕ) → E × QueryHistory d n → ℝ} (mr : ∀ n, Measurable (radius n)) (u : ℝ) :
    let T (n : ℕ) (v : E × Ω) := markedTotals D (π.shellTruncatedMark mark radius) n (π.observedPast cfg n v)
    (ν.prod μ) {v | ∃ n, u ≤ (1-Real.exp (-1))*(T n v).1 - (T n v).2} ≤ ENNReal.ofReal (Real.exp (-u)) ∧
    (ν.prod μ) {v | ∃ n, (Real.exp 1-1)*(T n v).1 + u ≤ (T n v).2} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  intro T
  have mt n := π.measurableSet_shellTruncatedMark (mark := mark) (hm n) (mr n)
  constructor
  · simpa only [neg_one_mul,← sub_eq_add_neg] using π.marked_play_maximal hp hc hd hD hb ν mt (-1) u
  · apply le_trans (measure_mono ?_) (π.marked_play_maximal hp hc hd hD hb ν mt 1 u)
    rintro v ⟨n,h⟩
    refine ⟨n,?_⟩
    change u ≤ (1-Real.exp 1)*(T n v).1 + 1*(T n v).2
    linarith

/-- The active-volume estimate of Proposition 3.2 at any fixed level p,
with the prospective buffered mark of the paper. -/
theorem buffered_active_volume_tail (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] {U : Set (Space d)} (mU : MeasurableSet U)
    (x : Space d) (r : ℝ) (m H : ℕ) (p : ℝ≥0∞)
    {radius : (n : ℕ) → E × QueryHistory d n → ℝ} (mr : ∀ n, Measurable (radius n)) (u : ℝ) :
    let mark : QueryMark d E := fun n s => bufferedActive μ cfg D U x r m H p s.2 (π.action n s).1
    let T (n : ℕ) (v : E × Ω) := markedTotals D (π.shellTruncatedMark mark radius) n (π.observedPast cfg n v)
    (ν.prod μ) {v | ∃ n, u ≤ (1-Real.exp (-1))*(T n v).1 - (T n v).2} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  intro mark T
  let := hp.isProbabilityMeasure
  apply (π.marked_count_volume_tails (mark := mark) hp hc hd hD hb ν _ mr u).1
  intro n
  exact measurableSet_bufferedActive hc hb mU x r m H p measurable_fst.snd
    (((π.measurable_action n).comp measurable_fst).fst) measurable_snd

/-- The same active-volume estimate for the unbuffered escape integral. -/
theorem unbuffered_active_volume_tail (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] {U Q : Set (Space d)} (mU : MeasurableSet U) (mQ : MeasurableSet Q)
    (m H : ℕ) (p : ℝ≥0∞) {radius : (n : ℕ) → E × QueryHistory d n → ℝ}
    (mr : ∀ n, Measurable (radius n)) (u : ℝ) :
    let mark : QueryMark d E := fun n s => unbufferedActive μ cfg D U Q m H p s.2 (π.action n s).1
    let T (n : ℕ) (v : E × Ω) := markedTotals D (π.shellTruncatedMark mark radius) n (π.observedPast cfg n v)
    (ν.prod μ) {v | ∃ n, u ≤ (1-Real.exp (-1))*(T n v).1 - (T n v).2} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  intro mark T
  let := hp.isProbabilityMeasure
  apply (π.marked_count_volume_tails (mark := mark) hp hc hd hD hb ν _ mr u).1
  intro n
  exact measurableSet_unbufferedActive hc hb mU mQ m H p measurable_fst.snd
    (((π.measurable_action n).comp measurable_fst).fst) measurable_snd

end Capacity.Paper62.ProtectedPolicy
