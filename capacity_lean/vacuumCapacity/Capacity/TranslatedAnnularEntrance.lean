import Capacity.PoissonTranslation
import Capacity.PrefixConcatenation

/-! Translation of Lemma 5 to a fixed explored obstacle and an arbitrary center.
The initial value is included so that the deterministic success theorem applies
directly to every path in the event, not merely almost surely. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

def translatedEntrance {d : ℕ} (L : ℝ) (y w : Space d) (A : Set (Space d)) :
    Set (Path d) :=
  {v | v 0 = w ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ annularEntranceTime d L → v k ∈ ball y L ∧ v k ∉ A) ∧
    v (annularEntranceTime d L) ∈ ball y ((1 - 1 / (d : ℝ)) * L)}

theorem measurableSet_translatedEntrance {d : ℕ} (L : ℝ) (y w : Space d)
    {A : Set (Space d)} (hA : MeasurableSet A) :
    MeasurableSet (translatedEntrance L y w A) := by
  unfold translatedEntrance
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
    ((MeasurableSet.iInter (fun k ↦ MeasurableSet.iInter (fun _ ↦
      MeasurableSet.iInter (fun _ ↦
        (measurableSet_ball.preimage (measurable_pi_apply k)).inter
          (hA.compl.preimage (measurable_pi_apply k)))))).inter
      (measurableSet_ball.preimage (measurable_pi_apply _)))

theorem translatedEntrance_frozen {d : ℕ} (L : ℝ) (y w : Space d)
    (A : Set (Space d)) (v : Path d) :
    freezePath (annularEntranceTime d L) v ∈ translatedEntrance L y w A ↔
      v ∈ translatedEntrance L y w A := by
  simp only [translatedEntrance, mem_ofPred_eq, freezePath, min_self]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  exact forall_congr' (fun hk ↦ by rw [min_eq_left hk])

theorem UnitPoissonCountLaw.translated_annular_entrance
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    {K L : ℝ} (hentrance : AnnularEntranceAtScale (poissonGreedyLaw μ config) K L)
    (y w : Space d) {A : Set (Space d)} (hA : MeasurableSet A)
    (hw : w ∈ ball y L) (hshell : A ⊆ (ball y (L - K * Real.sqrt d))ᶜ)
    (hwA : w ∈ A) (hvol : volume (ball y L ∩ A) ≤ 1 / 4) :
    ENNReal.ofReal (L ^ (-(101 / 100 : ℝ))) ≤
      poissonGreedyLaw μ config w (translatedEntrance L y w A) := by
  let F := {z : Space d | y + z ∈ A} ∩ ball 0 L
  have hF : MeasurableSet F := (hA.preimage (measurable_const.add measurable_id)).inter
    measurableSet_ball
  have hdist (z : Space d) : dist (y + z) y = dist z 0 := by simp [dist_eq_norm]
  have hFvol : volume F = volume (ball y L ∩ A) := by
    have he : F = (fun z : Space d ↦ y + z) ⁻¹' (ball y L ∩ A) := by
      ext z
      simp only [F, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_ball, hdist]
      exact and_comm
    rw [he, measure_preimage_add]
  have houter : F ⊆ ball 0 L \ ball 0 (L - K * Real.sqrt d) := by
    intro z hz
    refine ⟨hz.2, ?_⟩
    have hh := hshell hz.1
    simpa only [mem_compl_iff, mem_ball, hdist] using hh
  have hstart : w - y ∈ ball (0 : Space d) L \ ball 0 (L - K * Real.sqrt d) := by
    constructor
    · simpa only [mem_ball, dist_eq_norm, sub_zero] using hw
    · simpa only [mem_compl_iff, mem_ball, dist_eq_norm, sub_zero] using hshell hwA
  have he := hentrance (w - y) hstart F hF houter (hFvol ▸ hvol)
  have hm := measurableSet_translatedEntrance L y w hA
  have ha : MeasurableSet (annularEntranceEvent L F) := by
    have heq : (1 - 1 / (d : ℝ)) * L = L - L / d := by ring
    simpa only [annularEntranceEvent, annularRung, heq] using
      measurableSet_annularRung L hF (annularEntranceTime d L) (L / d)
  rw [poissonGreedyLaw, Measure.map_apply_of_aemeasurable
    (hProcess.greedyPath_aemeasurable (w - y)) ha] at he
  rw [poissonGreedyLaw, Measure.map_apply_of_aemeasurable
    (hProcess.greedyPath_aemeasurable w) hm]
  have ht := hProcess.greedy_path_event_translation y (w - y) hm
  rw [add_sub_cancel] at ht
  change ENNReal.ofReal (L ^ (-(101 / 100 : ℝ))) ≤
    μ {ω | greedyPath (config ω).1 w ∈ translatedEntrance L y w A}
  rw [ht]
  apply he.trans (measure_mono ?_)
  intro ω hω
  refine ⟨by simp, ?_, ?_⟩
  · intro k hk hkN
    have hh := hω.1 k hk hkN
    refine ⟨by simpa only [mem_ball, hdist] using hh.1, ?_⟩
    exact fun h ↦ hh.2 ⟨h, hh.1⟩
  · simpa only [mem_ball, hdist] using hω.2

end Capacity
