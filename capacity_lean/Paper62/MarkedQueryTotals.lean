import Paper62.MarkedQueryExponential
import Paper62.ProtectedPlay

/-! The cumulative marked new volume and marked discoveries along
completed protected query records. Marks may depend on the seed, all
prior records and the prospective spatial location. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62

variable {d : ℕ} {E : Type*} [MeasurableSpace E]

abbrev QueryMark (d : ℕ) (E : Type*) := (n : ℕ) → E × QueryHistory d n → Set (Space d)

def newlyMarked (D : Set (Space d)) (mark : QueryMark d E) {n : ℕ} (s : E × QueryHistory d n) :=
  unseenRegion D s.2 ∩ mark n s

def markedIncrement (D : Set (Space d)) (mark : QueryMark d E) {n : ℕ} (s : E × QueryHistory d n)
    (a : ProtectedQuery d) : ℝ × ℕ :=
  (volume.real (newlyMarked D mark s ∩ closedBall a.center a.radius),
    queryMarkedCount (newlyMarked D mark s) a.outcome)

def markedTotals (D : Set (Space d)) (mark : QueryMark d E) :
    (n : ℕ) → E × QueryHistory d n → ℝ × ℕ
  | 0, _ => 0
  | n+1, s =>
    let past := (s.1,Fin.init s.2)
    markedTotals D mark n past + markedIncrement D mark past (s.2 (Fin.last n))

theorem measurableSet_newlyMarked {D : Set (Space d)} (hD : MeasurableSet D) {mark : QueryMark d E}
    {n : ℕ} (hm : MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1}) :
    MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ newlyMarked D mark p.1} :=
  ((measurableSet_unseenRegion hD).preimage (measurable_fst.snd.prodMk measurable_snd)).inter hm

theorem measurable_markedIncrement {D : Set (Space d)} (hD : MeasurableSet D) {mark : QueryMark d E} {n : ℕ}
    (hm : MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1}) :
    Measurable (fun p : (E × QueryHistory d n) × ProtectedQuery d => markedIncrement D mark p.1 p.2) := by
  let Z := E × QueryHistory d n
  have mw := measurableSet_newlyMarked (mark := mark) (n := n) hD hm
  let A := {p : (Z × ProtectedQuery d) × Space d | p.2 ∈ newlyMarked D mark p.1.1 ∩
    closedBall p.1.2.center p.1.2.radius}
  have ma : MeasurableSet A := (mw.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
    (measurableSet_le (measurable_snd.dist (ProtectedQuery.measurable_center.comp measurable_fst.snd))
      (ProtectedQuery.measurable_radius.coe_nnreal_real.comp measurable_fst.snd))
  have mv : Measurable (fun p : Z × ProtectedQuery d => volume.real (Prod.mk p ⁻¹' A)) :=
    (measurable_measure_prodMk_left (ν := (volume : Measure (Space d))) ma).ennreal_toReal
  let loc : QueryOutcome d → Space d := Sum.elim id (fun _ => 0)
  have ml : Measurable loc := measurable_id.sumElim measurable_const
  let good := {p : Z × ProtectedQuery d | p.2.outcome ∈ range Sum.inl ∧ loc p.2.outcome ∈ newlyMarked D mark p.1}
  have mo : Measurable (fun p : Z × ProtectedQuery d => p.2.outcome) := ProtectedQuery.measurable_outcome.comp measurable_snd
  have hit := (measurableSet_range_inl (α := Space d) (β := Unit)).preimage mo
  have pair : Measurable (fun p : Z × ProtectedQuery d => (p.1,loc p.2.outcome)) := measurable_fst.prodMk (ml.comp mo)
  have inside := mw.preimage pair
  have mg : MeasurableSet good := hit.inter inside
  have he (p : Z × ProtectedQuery d) : queryMarkedCount (newlyMarked D mark p.1) p.2.outcome =
      good.indicator (fun _ => 1) p := by
    cases h : p.2.outcome <;> simp [queryMarkedCount,good,loc,h,indicator]
  have mc : Measurable (fun p : Z × ProtectedQuery d => queryMarkedCount (newlyMarked D mark p.1) p.2.outcome) := by
    simp_rw [he]
    exact measurable_const.indicator mg
  exact mv.prodMk mc

omit [MeasurableSpace E] in
@[simp] theorem markedTotals_snoc (D : Set (Space d)) (mark : QueryMark d E) (n : ℕ)
    (e : E) (h : QueryHistory d n) (a : ProtectedQuery d) :
    markedTotals D mark (n+1) (e,Fin.snoc h a) =
      markedTotals D mark n (e,h) + markedIncrement D mark (e,h) a := by
  simp [markedTotals,Fin.init_snoc]

theorem measurable_markedTotals {D : Set (Space d)} (hD : MeasurableSet D) {mark : QueryMark d E}
    (hm : ∀ n, MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1})
    (n : ℕ) : Measurable (markedTotals D mark n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let past (s : E × QueryHistory d (n+1)) := (s.1,Fin.init s.2)
    have mp : Measurable past := measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
      (measurable_pi_apply i.castSucc).comp measurable_snd)
    let q (s : E × QueryHistory d (n+1)) := s.2 (Fin.last n)
    have mq : Measurable q := (measurable_pi_apply (Fin.last n)).comp measurable_snd
    have mi := (measurable_markedIncrement (mark := mark) (n := n) hD (hm n)).comp (mp.prodMk mq)
    change Measurable (fun s => markedTotals D mark n (past s) + markedIncrement D mark (past s) (q s))
    exact (ih.comp mp).add mi

end Capacity.Paper62
