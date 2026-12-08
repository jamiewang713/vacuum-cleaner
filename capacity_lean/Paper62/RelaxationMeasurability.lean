import Paper62.BaseH2
import Mathlib.Topology.Instances.Real.Lemmas

/-! Measurability of the H2 test on projected traces, including all real radii. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology
namespace Capacity.Paper62
variable {d : ℕ} {X : Type*} [MeasurableSpace X]

private def recordedPoint (a : ProtectedQuery d) : Space d := a.outcome.elim id (fun _ => 0)

private theorem measurable_recordedPoint : Measurable (recordedPoint (d:=d)) :=
  (measurable_id.sumElim measurable_const).comp ProtectedQuery.measurable_outcome

private theorem record_exists (a : ProtectedQuery d) (P : Space d → Prop) :
    (∃ w, a.discovery = some w ∧ P w) ↔ a.outcome ∈ hitRegion univ ∧ P (recordedPoint a) := by
  cases h : a.discovery <;> simp [recordedPoint,ProtectedQuery.outcome,hitRegion,h]

private theorem measurable_card_filter {ι : Type*} (I : Finset ι) (P : X → ι → Prop)
    (m : ∀ i, MeasurableSet {x | P x i}) : Measurable (fun x => (I.filter (P x)).card) := by
  classical
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite (m i) measurable_const measurable_const

theorem measurable_protectedCount_ball {tr : X → ℕ → ProtectedQuery d} (mt : Measurable tr)
    (n : ℕ) {w : X → Space d} (mw : Measurable w) (r : ℝ) :
    Measurable fun x => protectedCount (tr x) n (ball (w x) r) := by
  apply measurable_card_filter
  intro i
  have mi := (measurable_pi_apply i).comp mt
  have seteq : {x | ∃ y ∈ ball (w x) r, (tr x i).discovery = some y} =
      {x | (tr x i).outcome ∈ hitRegion univ} ∩ {x | dist (recordedPoint (tr x i)) (w x) < r} := by
    ext x
    simpa only [mem_ofPred_eq,mem_inter_iff,mem_ball,and_comm] using record_exists (tr x i) (fun y => dist y (w x) < r)
  rw [seteq]
  exact ((measurableSet_hitRegion MeasurableSet.univ).preimage (ProtectedQuery.measurable_outcome.comp mi)).inter
    (measurableSet_lt ((measurable_recordedPoint.comp mi).dist mw) measurable_const)

theorem measurable_protectedMass_ball {D : Set (Space d)} (hb : Bornology.IsBounded D)
    {tr : X → ℕ → ProtectedQuery d} (mt : Measurable tr) (n : ℕ) {w : X → Space d} (mw : Measurable w) (r : ℝ) :
    Measurable fun x => protectedMass D (tr x) n (ball (w x) r) := by
  have near := measurableSet_near_completedSweep (n:=n) hb
    (measurable_pi_lambda _ (fun (i : Fin n) => ((measurable_pi_apply (i:ℕ)).comp mt).comp (measurable_fst (β:=Space d))))
    measurable_snd (by norm_num : (0:ℝ) ≤ 1)
  change MeasurableSet {p : X × Space d | p.2 ∈ cthickening 1 (completedSweep D (fun i : Fin n => tr p.1 (i:ℕ)))} at near
  simp_rw [completedSweep_eq_protectedHistory] at near
  have inside : MeasurableSet {p : X × Space d | p.2 ∈ ball (w p.1) r} :=
    measurableSet_lt (measurable_snd.dist (mw.comp measurable_fst)) measurable_const
  exact (measurable_measure_prodMk_left (ν:=volume) (near.inter inside)).add
    (Measurable.of_discrete.comp (measurable_protectedCount_ball mt n mw r))

theorem measurableSet_all_relaxed_radii {D : Set (Space d)} (hb : Bornology.IsBounded D)
    {tr : X → ℕ → ProtectedQuery d} (mt : Measurable tr) (n : ℕ) {w : X → Space d} (mw : Measurable w) (a R : ℝ) :
    MeasurableSet {x | ∀ s ∈ Icc a R, protectedMass D (tr x) n (ball (w x) s) ≤ ENNReal.ofReal (s^6)} := by
  let M (x : X) (s : ℝ) := protectedMass D (tr x) n (ball (w x) s)
  have mono (x : X) : Monotone (M x) := by
    intro s t h
    apply add_le_add (measure_mono (inter_subset_inter_right _ (ball_subset_ball h)))
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hr,y,hy,hit⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hr,y,ball_subset_ball h hy,hit⟩
  have eq : {x | ∀ s ∈ Icc a R, M x s ≤ ENNReal.ofReal (s^6)} =
      {x | a ≤ R → M x R ≤ ENNReal.ofReal (R^6)} ∩
      {x | ∀ t : ℚ, (t:ℝ) ∈ Icc a R → M x t ≤ ENNReal.ofReal ((t:ℝ)^6)} := by
    ext x
    constructor
    · intro h; exact ⟨fun ha => h R ⟨ha,le_rfl⟩,fun t ht => h t ht⟩
    · rintro ⟨last,rats⟩ s hs
      rcases hs.2.lt_or_eq with lt|rfl
      · obtain ⟨u,_,above,lim⟩ := Real.exists_seq_rat_strictAnti_tendsto s
        apply le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (lim.pow 6))
        filter_upwards [lim.eventually_lt_const lt] with j hj
        exact (mono x (above j).le).trans (rats (u j) ⟨hs.1.trans (above j).le,hj.le⟩)
      · exact last hs.1
  change MeasurableSet {x | ∀ s ∈ Icc a R, M x s ≤ ENNReal.ofReal (s^6)}
  rw [eq]
  simp only [ofPred_forall]
  exact (MeasurableSet.iInter fun _ => measurableSet_le (measurable_protectedMass_ball hb mt n mw R) measurable_const).inter
    (MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => measurableSet_le (measurable_protectedMass_ball hb mt n mw (t:ℚ)) measurable_const)

theorem measurableSet_relaxationWindow (o : Space d) (R s₀ δ : ℝ) (u L : ℕ) :
    MeasurableSet {tr : ℕ → ProtectedQuery d | relaxationWindow o R s₀ δ tr u L} := by
  let w (j : ℕ) (tr : ℕ → ProtectedQuery d) := recordedPoint (tr (u+j))
  have mw j : Measurable (w j) := measurable_recordedPoint.comp (measurable_pi_apply (u+j))
  have hit j : MeasurableSet {tr : ℕ → ProtectedQuery d | (tr (u+j)).outcome ∈ hitRegion univ} :=
    (measurableSet_hitRegion MeasurableSet.univ).preimage (ProtectedQuery.measurable_outcome.comp (measurable_pi_apply (u+j)))
  simp only [relaxationWindow,ofPred_and]
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    apply MeasurableSet.iInter; intro j; apply MeasurableSet.iInter; intro _
    have eq (tr : ℕ → ProtectedQuery d) : (∃ y ∈ ball o (2*R), (tr (u+j)).discovery = some y ∧
        dist (tr (u+j)).center y ≤ 4*max s₀ (⌈R^δ⌉₊:ℝ)) ↔
        (tr (u+j)).outcome ∈ hitRegion univ ∧ w j tr ∈ ball o (2*R) ∧ dist (tr (u+j)).center (w j tr) ≤ 4*max s₀ (⌈R^δ⌉₊:ℝ) := by
      exact (exists_congr fun _ => and_left_comm).trans (record_exists (tr (u+j))
        (fun y => y ∈ ball o (2*R) ∧ dist (tr (u+j)).center y ≤ 4*max s₀ (⌈R^δ⌉₊:ℝ)))
    simp only [eq,ofPred_and]
    exact (hit j).inter ((measurableSet_ball.preimage (mw j)).inter
      (measurableSet_le (((ProtectedQuery.measurable_center (d:=d)).comp (measurable_pi_apply (u+j))).dist (mw j)) measurable_const))
  · apply measurableSet_le (measurable_const (a := min L ⌈0.9*(L:ℝ)+1⌉₊))
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.measurable_fun_sum; intro j _
    apply Measurable.ite _ measurable_const measurable_const
    simp only [record_exists,ofPred_and]
    exact (hit j).inter (measurableSet_all_relaxed_radii isBounded_ball measurable_id (u+j+1) (mw j) s₀ R)

end Capacity.Paper62
