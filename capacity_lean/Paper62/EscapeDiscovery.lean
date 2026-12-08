import Paper62.EscapeContinuationLaw

/-! The escape probability at a discovery on page 10. A successful
continuation is an event in the actual completed records. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62

/-- Each of the next H records is a discovery. The lag-m test and
the spending test at lags H/2 through H use the discovery locations. -/
def escapeDiscoveryEvent {d : ℕ} (Q U : Set (Space d)) (n m H : ℕ) : Set (QueryHistory d (n+H)) :=
  {g | ∀ i : Fin H, ∃ w, (g (Fin.natAdd n i)).discovery = some w ∧
    (m ≤ i.val+1 → w ∉ Q) ∧ (H/2 ≤ i.val+1 → w ∈ U)}

theorem measurableSet_escapeDiscoveryEvent {d : ℕ} {Q U : Set (Space d)} (mQ : MeasurableSet Q)
    (mU : MeasurableSet U) (n m H : ℕ) : MeasurableSet (escapeDiscoveryEvent Q U n m H) := by
  unfold escapeDiscoveryEvent
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  let K := {w : Space d | (m ≤ i.val+1 → w ∉ Q) ∧ (H/2 ≤ i.val+1 → w ∈ U)}
  have mk : MeasurableSet K := by
    simp only [K,ofPred_and,ofPred_forall]
    exact (MeasurableSet.iInter fun _ => mQ.compl).inter (MeasurableSet.iInter fun _ => mU)
  let B := Sum.inl (β := Unit) '' K
  have mb : MeasurableSet B := measurableSet_sum_iff.mpr ⟨by simpa [B,Sum.inl_injective.preimage_image] using mk,by simp [B]⟩
  have mq : Measurable (fun g : QueryHistory d (n+H) => (g (Fin.natAdd n i)).outcome) :=
    ProtectedQuery.measurable_outcome.comp (measurable_pi_apply _)
  convert mb.preimage mq using 1
  ext g
  cases he : (g (Fin.natAdd n i)).discovery <;> simp [B,K,ProtectedQuery.outcome,he]

theorem bufferedEscapeProbability_le_escapeProbability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (D : Set (Space d)) {U Q A : Set (Space d)}
    (mU : MeasurableSet U) (mQ : MeasurableSet Q) (mA : MeasurableSet A) (m H : ℕ) {z w : Space d}
    (hw : dist w z < 4) :
    bufferedEscapeProbability μ cfg D U Q A m H z ≤ escapeProbability μ cfg D U Q A m H w := by
  let s := w-z
  have hs : ‖s‖ < 4 := by simpa [s,dist_eq_norm] using hw
  have law := hp.greedy_path_event_translation s z (measurableSet_capacityEscapeEvent D mU mQ mA m H)
  rw [show s+z = w from sub_add_cancel ..] at law
  unfold bufferedEscapeProbability escapeProbability poissonGreedyLaw
  rw [Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable z) (measurableSet_bufferedEscapeEvent D mU Q A m H),
    Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable w) (measurableSet_capacityEscapeEvent D mU mQ mA m H)]
  apply le_trans _ law.symm.le
  apply measure_mono
  intro ω hω
  change (fun k => s + greedyPath (cfg ω).1 z k) ∈ capacityEscapeEvent D U Q A m H
  simpa only [add_comm s] using bufferedEscape_translate hω s hs

namespace ProtectedPolicy
variable {d n : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}

/-- At a fixed past and interior next center, the actual H-query
continuation succeeds with at least the fresh unbuffered escape probability.
The boundary-null assumption holds for every ball in positive dimension. -/
theorem escapeProbability_le_discoveries (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    {D U Q : Set (Space d)} (hbd : volume (frontier D) = 0) (mU : MeasurableSet U) (mQ : MeasurableSet Q)
    (π : ProtectedPolicy d D E) (e : E) (h : QueryHistory d n) {w : Space d} (hc : (π.action n (e,h)).1 = w)
    (hw : w ∈ D) (m H : ℕ) :
    escapeProbability μ cfg D U Q (completedSweep D h) m H w ≤
      μ {ω | π.continueFrom e h (cfg ω) H ∈ escapeDiscoveryEvent Q U n m H} := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  unfold escapeProbability poissonGreedyLaw
  rw [Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable w)
    (measurableSet_capacityEscapeEvent D mU mQ (isClosed_completedSweep D h).measurableSet m H)]
  apply measure_mono_ae
  filter_upwards [hp.ae_infinite hd,hp.radial_injective_ae hd w,hp.disjoint_null_set_ae
    (measurableSet_singleton w) (measure_singleton w),hp.greedyPath_avoids_null_set_ae hd (fun _ => w)
    isClosed_frontier.measurableSet hbd] with ω hi ht hstart hbdry hv
  let q := cfg ω
  let v := greedyPath q.1 w
  have hmem (k : ℕ) (hk : k < H) : v (k+1) ∈ D := by
    have hr : 0 < dist (v k) (v (k+1)) := dist_pos.mpr (greedyPath_step_ne q.2 hi w k).symm
    have hcl := closure_mono (hv.1 k hk).2
    rw [closure_ball _ hr.ne'] at hcl
    have hin : v (k+1) ∈ closure D := hcl (mem_closedBall.mpr (by rw [dist_comm]))
    by_contra hnot
    exact hbdry k ⟨hin,fun hy => hnot (interior_subset hy)⟩
  have he := π.continueFrom_follows_fresh e h q w hi (fun hy => Set.disjoint_left.mp hstart hy rfl)
    ht hc hw H (fun k hk => unseenRegion_eq_diff_completedSweep D h ▸ ⟨hmem k hk,(hv.1 k hk).1⟩) (fun k hk => (hv.1 k hk).2)
  exact fun i => ⟨v (i+1),he i,fun hm => hv.2.1 _ ⟨hm,i.2⟩,fun hu => hv.2.2 _ ⟨hu,i.2⟩⟩

/-- The buffered comparison in the manuscript, for an arbitrary
admissible policy in its protected ball and a grid point less than
four units from the discovery. -/
theorem bufferedEscapeProbability_le_discoveries (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    (o : Space d) (R : ℝ) {U Q : Set (Space d)} (mU : MeasurableSet U) (mQ : MeasurableSet Q)
    (π : ProtectedPolicy d (ball o R) E) (e : E) (h : QueryHistory d n) {w z : Space d}
    (hc : (π.action n (e,h)).1 = w) (hw : w ∈ ball o R) (hz : dist w z < 4) (m H : ℕ) :
    bufferedEscapeProbability μ cfg (ball o R) U Q (completedSweep (ball o R) h) m H z ≤
      μ {ω | π.continueFrom e h (cfg ω) H ∈ escapeDiscoveryEvent Q U n m H} := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  exact (bufferedEscapeProbability_le_escapeProbability hp _ mU mQ (isClosed_completedSweep _ _).measurableSet m H hz).trans
    (π.escapeProbability_le_discoveries hp hd (measure_mono_null frontier_ball_subset_sphere (Measure.addHaar_sphere volume _ _))
      mU mQ e h hc hw m H)

end ProtectedPolicy
end Capacity.Paper62
