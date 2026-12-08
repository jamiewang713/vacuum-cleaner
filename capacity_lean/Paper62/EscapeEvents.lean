import Capacity.GreedyPathLaw
import Mathlib.MeasureTheory.Measure.Prod

/-! The two fresh-walk tests on pages 10 and 11. A landing is a positive
time, and the search leading to it sweeps an open ball. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62

/-- A path avoids the obstacle at each subsequent endpoint, keeps its search
balls inside the search domain, avoids the test set from lag m, and spends
the last half of the horizon in the specified inner region. -/
def capacityEscapeEvent {d : ℕ} (D U Q A : Set (Space d)) (m H : ℕ) : Set (Path d) :=
  {v | (∀ k < H, v (k+1) ∉ A ∧ ball (v k) (dist (v k) (v (k+1))) ⊆ D) ∧
    (∀ k ∈ Icc m H, v k ∉ Q) ∧ ∀ k ∈ Icc (H/2) H, v k ∈ U}

def bufferedEscapeEvent {d : ℕ} (D U Q A : Set (Space d)) (m H : ℕ) : Set (Path d) :=
  capacityEscapeEvent (D ∩ (cthickening 5 Dᶜ)ᶜ) (U ∩ (cthickening 5 Uᶜ)ᶜ)
    (cthickening 5 Q) (cthickening 5 A) m H

theorem capacityEscapeEvent_antitone {d : ℕ} (D U Q : Set (Space d)) {A B : Set (Space d)}
    (h : A ⊆ B) (m H : ℕ) : capacityEscapeEvent D U Q B m H ⊆ capacityEscapeEvent D U Q A m H :=
  fun _ hv => ⟨fun k hk => ⟨fun hw => (hv.1 k hk).1 (h hw),(hv.1 k hk).2⟩,hv.2⟩

theorem bufferedEscapeEvent_antitone {d : ℕ} (D U Q : Set (Space d)) {A B : Set (Space d)}
    (h : A ⊆ B) (m H : ℕ) : bufferedEscapeEvent D U Q B m H ⊆ bufferedEscapeEvent D U Q A m H :=
  capacityEscapeEvent_antitone _ _ _ (cthickening_subset_of_subset _ h) m H

private theorem searchBall_inside_iff {d : ℕ} (c v : Space d) (D : Set (Space d)) :
    ball c (dist c v) ⊆ D ↔ edist c v ≤ infEDist c Dᶜ := by
  rw [le_infEDist]
  constructor
  · intro hs y hy
    by_contra! h
    rw [edist_dist c v,edist_lt_ofReal] at h
    exact hy (hs (mem_ball.mpr ((dist_comm y c).trans_lt h)))
  · intro h y hy
    by_contra hnot
    have ht : edist c y < edist c v := by
      rw [edist_dist,edist_dist,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
      simpa only [dist_comm y c] using mem_ball.mp hy
    exact ht.not_ge (h y hnot)

/-- Measurability for a moving obstacle with a measurable membership
relation. The starting point and the path may also vary jointly. -/
theorem measurableSet_capacityEscape {d : ℕ} {X : Type*} [MeasurableSpace X] {A : X → Set (Space d)}
    (hA : MeasurableSet {p : X × Space d | p.2 ∈ A p.1}) (D : Set (Space d)) {U Q : Set (Space d)}
    (hU : MeasurableSet U) (hQ : MeasurableSet Q) {v : X → Path d} (hv : Measurable v) (m H : ℕ) :
    MeasurableSet {x | v x ∈ capacityEscapeEvent D U Q (A x) m H} := by
  have ev (n : ℕ) : Measurable (fun x => v x n) := (measurable_pi_apply n).comp hv
  change MeasurableSet {x | (∀ k < H, v x (k+1) ∉ A x ∧ ball (v x k) (dist (v x k) (v x (k+1))) ⊆ D) ∧
    (∀ k ∈ Icc m H, v x k ∉ Q) ∧ ∀ k ∈ Icc (H/2) H, v x k ∈ U}
  simp only [ofPred_and,ofPred_forall,searchBall_inside_iff]
  refine MeasurableSet.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_)
    ((MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hQ.preimage (ev k)).compl).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hU.preimage (ev k)))
  exact (hA.preimage (measurable_id.prodMk (ev (k+1)))).compl.inter
    (measurableSet_le ((ev k).edist (ev (k+1))) (continuous_infEDist.measurable.comp (ev k)))

theorem measurableSet_capacityEscapeEvent {d : ℕ} (D : Set (Space d)) {U Q A : Set (Space d)}
    (hU : MeasurableSet U) (hQ : MeasurableSet Q) (hA : MeasurableSet A) (m H : ℕ) :
    MeasurableSet (capacityEscapeEvent D U Q A m H) :=
  measurableSet_capacityEscape (A := fun _ => A) (hA.preimage measurable_snd) D hU hQ measurable_id m H

theorem measurableSet_bufferedEscapeEvent {d : ℕ} (D : Set (Space d)) {U : Set (Space d)}
    (hU : MeasurableSet U) (Q A : Set (Space d)) (m H : ℕ) : MeasurableSet (bufferedEscapeEvent D U Q A m H) :=
  measurableSet_capacityEscapeEvent _ (hU.inter isClosed_cthickening.measurableSet.compl)
    isClosed_cthickening.measurableSet isClosed_cthickening.measurableSet m H

/-- Shifting the fresh path by a displacement shorter than four units
preserves all the unbuffered requirements in the original regions. -/
theorem bufferedEscape_translate {d : ℕ} {D U Q A : Set (Space d)} {m H : ℕ} {v : Path d}
    (hv : v ∈ bufferedEscapeEvent D U Q A m H) (s : Space d) (hs : ‖s‖ < 4) :
    (fun k => v k + s) ∈ capacityEscapeEvent D U Q A m H := by
  have far {x : Space d} {S : Set (Space d)} (hx : x ∉ cthickening 5 S) : x+s ∉ S := by
    intro hy
    apply hx
    rw [mem_cthickening_iff]
    apply (infEDist_le_edist_of_mem hy).trans
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 5)]
    simpa [dist_eq_norm] using (show ‖s‖ ≤ 5 by linarith)
  refine ⟨fun k hk => ⟨far (hv.1 k hk).1,?_⟩,fun k hk => far (hv.2.1 k hk),
    fun k hk => not_not.mp (far (hv.2.2 k hk).2)⟩
  intro y hy
  have hball : y-s ∈ ball (v k) (dist (v k) (v (k+1))) := by
    have e : dist (y-s) (v k) = dist y (v k+s) := by
      rw [← dist_add_right (y-s) (v k) s,sub_add_cancel]
    simpa only [mem_ball,e,dist_add_right] using hy
  have hd := far ((hv.1 k hk).2 hball).2
  simpa using (not_not.mp hd : y-s+s ∈ D)

/-- The fresh probability, with explicit underlying cloud and starting point. -/
def escapeProbability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (cfg : Ω → Configuration d)
    (D U Q A : Set (Space d)) (m H : ℕ) (z : Space d) : ℝ≥0∞ :=
  poissonGreedyLaw μ cfg z (capacityEscapeEvent D U Q A m H)

def bufferedEscapeProbability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (cfg : Ω → Configuration d)
    (D U Q A : Set (Space d)) (m H : ℕ) (z : Space d) : ℝ≥0∞ :=
  poissonGreedyLaw μ cfg z (bufferedEscapeEvent D U Q A m H)

theorem escapeProbability_antitone {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cfg : Ω → Configuration d) (D U Q : Set (Space d)) (m H : ℕ) (z : Space d) :
    Antitone (fun A => escapeProbability μ cfg D U Q A m H z) :=
  fun _ _ h => measure_mono (capacityEscapeEvent_antitone D U Q h m H)

theorem bufferedEscapeProbability_antitone {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cfg : Ω → Configuration d) (D U Q : Set (Space d)) (m H : ℕ) (z : Space d) :
    Antitone (fun A => bufferedEscapeProbability μ cfg D U Q A m H z) :=
  fun _ _ h => measure_mono (bufferedEscapeEvent_antitone D U Q h m H)

theorem measurable_escapeProbability {d : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [SFinite μ] {cfg : Ω → Configuration d} (hc : Measurable cfg)
    (D : Set (Space d)) {U Q : Set (Space d)} (hU : MeasurableSet U) (hQ : MeasurableSet Q)
    (A : X → Set (Space d)) (ma : MeasurableSet {p : X × Space d | p.2 ∈ A p.1})
    {z : X → Space d} (mz : Measurable z) (m H : ℕ) :
    Measurable (fun x => escapeProbability μ cfg D U Q (A x) m H (z x)) := by
  let v (p : X × Ω) := greedyPath (cfg p.2).1 (z p.1)
  have mv : Measurable v := measurable_greedyPath (hc.comp measurable_snd) (mz.comp measurable_fst)
  let E := {p : X × Ω | v p ∈ capacityEscapeEvent D U Q (A p.1) m H}
  have me : MeasurableSet E := measurableSet_capacityEscape (A := fun p : X × Ω => A p.1)
    (ma.preimage (measurable_fst.fst.prodMk measurable_snd)) D hU hQ mv m H
  have h (x : X) : escapeProbability μ cfg D U Q (A x) m H (z x) = μ (Prod.mk x ⁻¹' E) := by
    apply Measure.map_apply (measurable_greedyPath hc measurable_const)
    exact measurableSet_capacityEscapeEvent D hU hQ (ma.preimage (measurable_const.prodMk measurable_id)) m H
  simp_rw [h]
  exact measurable_measure_prodMk_left me

end Capacity.Paper62
