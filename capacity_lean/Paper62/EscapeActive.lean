import Paper62.EscapeCapacity
import Paper62.EscapeDiscovery

/-! The active spatial marks for one query of §3.2. Their values use only
the past, the action and the prospective shell. A marked discovery has
the required conditional probability of an escape in the subsequent play. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}

def bufferedActive (μ : Measure Ω) (cfg : Ω → Configuration d) (D U : Set (Space d)) (x : Space d) (r : ℝ)
    (m H : ℕ) (p : ℝ≥0∞) (h : QueryHistory d n) (c : Space d) : Set (Space d) :=
  {w | ∃ k ∈ capacityGrid x r, dist w (capacityGridPoint k) < 4 ∧
    p ≤ bufferedEscapeProbability μ cfg D U (ball x (3*r)) (prospectiveSweep D h c (dist c w)) m H (capacityGridPoint k)}

def unbufferedActive (μ : Measure Ω) (cfg : Ω → Configuration d) (D U Q : Set (Space d)) (m H : ℕ)
    (p : ℝ≥0∞) (h : QueryHistory d n) (c : Space d) : Set (Space d) :=
  {w | w ∈ Q ∧ p ≤ escapeProbability μ cfg D U Q (prospectiveSweep D h c (dist c w)) m H w}

theorem bufferedActive_subset_testBall (hd : 0 < d) (D U : Set (Space d)) (x : Space d)
    {r : ℝ} (hr : 4 ≤ r) (m H : ℕ) (p : ℝ≥0∞) (h : QueryHistory d n) (c : Space d) :
    bufferedActive μ cfg D U x r m H p h c ⊆ ball x (3*r) := by
  rintro w ⟨k,hk,hw,_⟩
  have hk' : dist (capacityGridPoint k) x < 2*r := (mem_capacityGrid hd x r k).mp hk
  apply (dist_triangle w (capacityGridPoint k) x).trans_lt
  linarith

theorem measurableSet_bufferedActive {X : Type*} [MeasurableSpace X] [SFinite μ] (hc : Measurable cfg)
    {D U : Set (Space d)} (hD : Bornology.IsBounded D) (hU : MeasurableSet U) (x : Space d) (r : ℝ)
    (m H : ℕ) (p : ℝ≥0∞) {h : X → QueryHistory d n} (mh : Measurable h) {c w : X → Space d}
    (mc : Measurable c) (mw : Measurable w) :
    MeasurableSet {t | w t ∈ bufferedActive μ cfg D U x r m H p (h t) (c t)} := by
  let A (t : X) := prospectiveSweep D (h t) (c t) (dist (c t) (w t))
  have ma : MeasurableSet {s : X × Space d | s.2 ∈ cthickening 5 (A s.1)} :=
    measurableSet_near_prospectiveSweep hD (mh.comp measurable_fst) (mc.comp measurable_fst)
      measurable_snd ((mc.dist mw).comp measurable_fst) (by norm_num)
  change MeasurableSet {t | ∃ k ∈ capacityGrid x r, dist (w t) (capacityGridPoint k) < 4 ∧ p ≤
    bufferedEscapeProbability μ cfg D U (ball x (3*r)) (A t) m H (capacityGridPoint k)}
  rw [show {t | ∃ k ∈ capacityGrid x r, dist (w t) (capacityGridPoint k) < 4 ∧ p ≤
      bufferedEscapeProbability μ cfg D U (ball x (3*r)) (A t) m H (capacityGridPoint k)} =
      ⋃ k ∈ capacityGrid x r, {t | dist (w t) (capacityGridPoint k) < 4 ∧ p ≤
        bufferedEscapeProbability μ cfg D U (ball x (3*r)) (A t) m H (capacityGridPoint k)} by
    ext t
    simp only [mem_iUnion,exists_prop,mem_ofPred_eq]]
  apply (capacityGrid x r).measurableSet_biUnion
  intro k _
  exact (measurableSet_lt (mw.dist measurable_const) measurable_const).inter
    (measurableSet_le measurable_const (measurable_escapeProbability hc _ (hU.inter isClosed_cthickening.measurableSet.compl)
      isClosed_cthickening.measurableSet (fun t => cthickening 5 (A t)) ma (measurable_const (a := capacityGridPoint k)) m H))

theorem measurableSet_unbufferedActive {X : Type*} [MeasurableSpace X] [SFinite μ] (hc : Measurable cfg)
    {D U Q : Set (Space d)} (hD : Bornology.IsBounded D) (hU : MeasurableSet U) (hQ : MeasurableSet Q)
    (m H : ℕ) (p : ℝ≥0∞) {h : X → QueryHistory d n} (mh : Measurable h) {c w : X → Space d}
    (mc : Measurable c) (mw : Measurable w) :
    MeasurableSet {t | w t ∈ unbufferedActive μ cfg D U Q m H p (h t) (c t)} := by
  let A (t : X) := prospectiveSweep D (h t) (c t) (dist (c t) (w t))
  have ma : MeasurableSet {s : X × Space d | s.2 ∈ cthickening 0 (A s.1)} :=
    measurableSet_near_prospectiveSweep hD (mh.comp measurable_fst) (mc.comp measurable_fst)
      measurable_snd ((mc.dist mw).comp measurable_fst) le_rfl
  have e (t : X) : cthickening 0 (A t) = A t := by
    rw [cthickening_zero,(isClosed_prospectiveSweep D (h t) _ _).closure_eq]
  exact (hQ.preimage mw).inter (measurableSet_le measurable_const
    (measurable_escapeProbability hc D hU hQ A (by simpa only [e] using ma) mw m H))

namespace ProtectedPolicy

/-- A buffered marked discovery starts an escape trial with conditional
success probability at least its level. The new history contains the
entire ball tested through this discovery. -/
theorem buffered_active_discovery_escape {E : Type*} [MeasurableSpace E] (hp : UnitPoissonCountLaw μ cfg)
    (hd : 0 < d) (o : Space d) (R : ℝ) {U : Set (Space d)} (mU : MeasurableSet U)
    (x : Space d) (r : ℝ) (π : ProtectedPolicy d (ball o R) E) (e : E) (h : QueryHistory d n)
    (c : Space d) {w : Space d} (hw : w ∈ ball o R) (m H : ℕ) (p : ℝ≥0∞)
    (ha : w ∈ bufferedActive μ cfg (ball o R) U x r m H p h c) :
    let g : QueryHistory d (n+1) := Fin.snoc h (queryRecord c 0 (.inl w))
    p ≤ μ {ω | π.continueFrom e g (cfg ω) H ∈ escapeDiscoveryEvent (ball x (3*r)) U (n+1) m H} := by
  intro g
  obtain ⟨k,_,hz,hp'⟩ := ha
  have hact : (π.action (n+1) (e,g)).1 = w := by
    have ha := π.next_center n (e,g)
    simpa only [g,Fin.snoc_last,queryRecord,ProtectedQuery.NextCenter] using ha
  have he : completedSweep (ball o R) g = prospectiveSweep (ball o R) h c (dist c w) := completedSweep_snoc ..
  rw [← he] at hp'
  exact hp'.trans (π.bufferedEscapeProbability_le_discoveries hp hd o R mU measurableSet_ball e g hact hw hz m H)

theorem unbuffered_active_discovery_escape {E : Type*} [MeasurableSpace E] (hp : UnitPoissonCountLaw μ cfg)
    (hd : 0 < d) (o : Space d) (R : ℝ) {U Q : Set (Space d)} (mU : MeasurableSet U) (mQ : MeasurableSet Q)
    (π : ProtectedPolicy d (ball o R) E) (e : E) (h : QueryHistory d n)
    (c : Space d) {w : Space d} (hw : w ∈ ball o R) (m H : ℕ) (p : ℝ≥0∞)
    (ha : w ∈ unbufferedActive μ cfg (ball o R) U Q m H p h c) :
    let g : QueryHistory d (n+1) := Fin.snoc h (queryRecord c 0 (.inl w))
    p ≤ μ {ω | π.continueFrom e g (cfg ω) H ∈ escapeDiscoveryEvent Q U (n+1) m H} := by
  intro g
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hact : (π.action (n+1) (e,g)).1 = w := by
    have ha := π.next_center n (e,g)
    simpa only [g,Fin.snoc_last,queryRecord,ProtectedQuery.NextCenter] using ha
  have he : completedSweep (ball o R) g = prospectiveSweep (ball o R) h c (dist c w) := completedSweep_snoc ..
  apply ha.2.trans
  rw [← he]
  exact π.escapeProbability_le_discoveries hp hd
    (measure_mono_null frontier_ball_subset_sphere (Measure.addHaar_sphere volume _ _)) mU mQ e g hact hw m H

end ProtectedPolicy
end Capacity.Paper62
