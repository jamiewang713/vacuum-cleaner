import Paper62.ProtectedQueryTrace
import Capacity.DemonMeasurability

/-! A preselected cutoff searches the actual unseen configuration. The two
outcomes retain the first atom or record that the entire cutoff was tested. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical

namespace Capacity.Paper62

abbrev QueryOutcome (d : ℕ) := Space d ⊕ Unit

def protectedSearch {d : ℕ} (U : Set (Space d)) (c : Space d) (L : ℝ≥0)
    (q : Configuration d) : QueryOutcome d :=
  let S := q.1 ∩ (U ∩ closedBall c L)
  if S.Nonempty then Sum.inl (nearestUnvisited S c ∅) else Sum.inr ()

def queryRecord {d : ℕ} (c : Space d) (L : ℝ≥0) : QueryOutcome d → ProtectedQuery d
  | .inl w => ⟨c,nndist c w,some w⟩
  | .inr _ => ⟨c,L,none⟩

theorem measurable_queryRadius {d : ℕ} (c : Space d) (L : ℝ≥0) :
    Measurable (fun o : QueryOutcome d => ((queryRecord c L o).radius : ℝ)) := by
  have he : (fun o : QueryOutcome d => ((queryRecord c L o).radius : ℝ)) =
      Sum.elim (fun w => dist c w) (fun _ => (L : ℝ)) := by
    funext o
    cases o <;> rfl
  rw [he]
  exact (measurable_const.dist measurable_id).sumElim measurable_const

theorem measurable_protectedSearch {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {q : Ω → Configuration d} (hq : Measurable q) {U : Ω → Set (Space d)}
    (hU : MeasurableSet {p : Ω × Space d | p.2 ∈ U p.1}) {c : Ω → Space d}
    (hc : Measurable c) {L : Ω → ℝ≥0} (hL : Measurable L) :
    Measurable (fun ω => protectedSearch (U ω) (c ω) (L ω) (q ω)) := by
  let A (ω : Ω) := U ω ∩ closedBall (c ω) (L ω)
  have hA : MeasurableSet {p : Ω × Space d | p.2 ∈ A p.1} :=
    hU.inter (measurableSet_le (measurable_snd.dist (hc.comp measurable_fst))
      (hL.coe_nnreal_real.comp measurable_fst))
  have hS := measurable_moving_restrictConfiguration hq hA
  have he : MeasurableSet {ω | ((q ω).1 ∩ A ω).Nonempty} :=
    measurableSet_exists_configuration hq hA
  have hm := measurable_nearestUnvisited hS hc (visited := fun _ => ∅)
    (by simp)
  exact Measurable.ite he (measurable_inl.comp hm) measurable_const

theorem protectedSearch_none_iff {d : ℕ} (U : Set (Space d)) (c : Space d) (L : ℝ≥0)
    (q : Configuration d) :
    protectedSearch U c L q = Sum.inr () ↔ Disjoint q.1 (U ∩ closedBall c L) := by
  simp only [protectedSearch]
  split_ifs with h
  · simp [Set.not_disjoint_iff.mpr h]
  · simpa only [true_iff,eq_self] using (Set.disjoint_left.mpr fun z hz ha => h ⟨z,hz,ha⟩)

theorem protectedSearch_hit_spec {d : ℕ} {U : Set (Space d)} {c w : Space d} {L : ℝ≥0}
    {q : Configuration d} (h : protectedSearch U c L q = Sum.inl w) :
    IsGreedyChoice (q.1 ∩ (U ∩ closedBall c L)) c ∅ w := by
  simp only [protectedSearch] at h
  split_ifs at h with he
  · cases h
    apply nearestUnvisited_isGreedyChoice (restrictConfiguration (U ∩ closedBall c L) q).2
    simpa [restrictConfiguration] using he

theorem protectedSearch_eq_of_choice {d : ℕ} {U : Set (Space d)} {c w : Space d} {L : ℝ≥0}
    {q : Configuration d} (hw : IsGreedyChoice (q.1 ∩ (U ∩ closedBall c L)) c ∅ w) :
    protectedSearch U c L q = Sum.inl w := by
  have he : (q.1 ∩ (U ∩ closedBall c L)).Nonempty := ⟨w,hw.1.1⟩
  simp only [protectedSearch,if_pos he]
  exact congrArg Sum.inl (nearestUnvisited_eq_of_isGreedyChoice (restrictConfiguration _ q).2 hw)

theorem protectedSearch_feasible {d : ℕ} {D U : Set (Space d)} (hU : U ⊆ D)
    (c : Space d) (L : ℝ≥0) (hL : c ∈ D → ∃ y ∉ D, dist c y = L) (q : Configuration d) :
    (queryRecord c L (protectedSearch U c L q)).Feasible D := by
  cases h : protectedSearch U c L q with
  | inl w => exact ⟨hU (protectedSearch_hit_spec h).1.1.2.1,rfl⟩
  | inr u => cases u; exact hL

/-- Agreement through the observed stopping radius suffices to reproduce
the entire observation, including a possibly unsuccessful query. -/
theorem protectedSearch_local {d : ℕ} (U : Set (Space d)) (c : Space d) (L : ℝ≥0)
    (q q' : Configuration d) (r : ℝ)
    (hr : ((queryRecord c L (protectedSearch U c L q)).radius : ℝ) ≤ r)
    (hag : ∀ z ∈ U ∩ closedBall c r, z ∈ q.1 ↔ z ∈ q'.1) :
    protectedSearch U c L q' = protectedSearch U c L q := by
  cases he : protectedSearch U c L q with
  | inl w =>
    rw [he] at hr
    change dist c w ≤ r at hr
    have hw := protectedSearch_hit_spec he
    have hw' := (hag w ⟨hw.1.1.2.1,mem_closedBall.mpr (by rwa [dist_comm])⟩).mp hw.1.1.1
    apply protectedSearch_eq_of_choice
    refine ⟨⟨⟨hw',hw.1.1.2⟩,hw.1.2⟩,?_⟩
    intro z hz
    by_cases ht : dist c z ≤ r
    · exact hw.2 z ⟨⟨(hag z ⟨hz.1.2.1,mem_closedBall.mpr (by rwa [dist_comm])⟩).mpr hz.1.1,hz.1.2⟩,hz.2⟩
    · have hlt := lt_of_le_of_lt hr (lt_of_not_ge ht)
      exact ⟨hlt.le,fun h => False.elim (hlt.ne h)⟩
  | inr u =>
    cases u
    rw [he] at hr
    have hdis := (protectedSearch_none_iff U c L q).mp he
    apply (protectedSearch_none_iff U c L q').mpr
    apply Set.disjoint_left.mpr
    intro z hz hA
    exact Set.disjoint_left.mp hdis ((hag z ⟨hA.1,closedBall_subset_closedBall hr hA.2⟩).mpr hz) hA

end Capacity.Paper62
