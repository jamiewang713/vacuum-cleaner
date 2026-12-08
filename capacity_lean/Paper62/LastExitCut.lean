import Paper62.CutOverlapGeometry
import Paper62.EscapeCapacity

/-! Last-exit comparison at a deterministic cut. The likelihood is
bounded on paths whose physical overlap at the cut is at most L. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}

/-- Integrating a fresh-walk probability against the law of the tip
uses a measurable translated path kernel, including at time zero. -/
theorem measurable_fresh_event (hp : UnitPoissonCountLaw μ cfg) {B : Set (Path d)} (mB : MeasurableSet B) :
    Measurable (fun x => poissonGreedyLaw μ cfg x B) := by
  let ν := poissonGreedyLaw μ cfg 0
  let := hp.greedyLaw_isProbabilityMeasure 0
  have shift : Measurable (fun p : Space d × Path d => fun i => p.1 + p.2 i) :=
    measurable_pi_lambda _ fun i => measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)
  have h (x : Space d) : poissonGreedyLaw μ cfg x B = ν ((fun v i => x+v i) ⁻¹' B) := by
    rw [congrFun hp.poissonGreedyLaw_eq_translatedFreshLaw x,translatedFreshLaw]
    exact Measure.map_apply (shift.comp (measurable_const.prodMk measurable_id)) mB
  simp_rw [h]
  exact measurable_measure_prodMk_left (ν := ν) (mB.preimage shift)

theorem escape_event_of_prefix {D U Q A : Set (Space d)} {m H : ℕ} {v w : Path d}
    (eq : ∀ i ≤ H, v i = w i) (h : w ∈ capacityEscapeEvent D U Q A m H) :
    v ∈ capacityEscapeEvent D U Q A m H := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [eq i hi.le,eq (i+1) hi]; exact h.1 i hi
  · rw [eq i hi.2]; exact h.2.1 i hi
  · rw [eq i hi.2]; exact h.2.2 i hi

def lastCutEvent (Z : Set (Space d)) (B : Set (Path d)) (t H : ℕ) (L : ℝ) :=
  {v : Path d | v t ∈ Z ∧ (fun i => v (t+i)) ∈ B ∧ cutOverlap v t (t+H) ≤ L}

theorem last_cut_likelihood_bound (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d) (x : Space d)
    (t H : ℕ) (L : ℝ) {Z : Set (Space d)} (mZ : MeasurableSet Z) {B : Set (Path d)} (mB : MeasurableSet B)
    (hprefix : ∀ v : Path d, freezePath H v ∈ B ↔ v ∈ B) :
    poissonGreedyLaw μ cfg x (lastCutEvent Z B t H L) ≤ ENNReal.ofReal (Real.exp L) *
      ∫⁻ v, Z.indicator (fun z => poissonGreedyLaw μ cfg z B) (v t) ∂poissonGreedyLaw μ cfg x := by
  let law := poissonGreedyLaw μ cfg
  let C := {p : Path d × Path d | p.1 t ∈ Z ∧ p.2 ∈ B ∧ volume.real (openSearchHistory p.1 t ∩ openSearchHistory p.2 H) ≤ L}
  let M := ENNReal.ofReal (Real.exp L)
  have mC : MeasurableSet C := (mZ.preimage ((measurable_pi_apply t).comp measurable_fst)).inter
    ((mB.preimage measurable_snd).inter (measurableSet_le (measurable_pair_overlap t H) measurable_const))
  have ms : Measurable (fun (v : Path d) (i : ℕ) => v (t+i)) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have mE : MeasurableSet (lastCutEvent Z B t H L) := (mZ.preimage (measurable_pi_apply t)).inter
    ((mB.preimage ms).inter (measurableSet_le (measurable_cutOverlap t (t+H)) measurable_const))
  have frozen (v : Path d) (n : ℕ) : openSearchHistory (freezePath n v) n = openSearchHistory v n :=
    openSearchHistory_congr fun i hi => by simp [freezePath,min_eq_left hi]
  have eq : (fun ω => greedyPath (cfg ω).1 x) ⁻¹' lastCutEvent Z B t H L =
      {ω | (greedyPrefix x t (cfg ω),fun i => greedyPath (cfg ω).1 x (t+min i H)) ∈ C} := by
    ext ω
    let v := greedyPath (cfg ω).1 x
    change (v t ∈ Z ∧ (fun i => v (t+i)) ∈ B ∧ cutOverlap v t (t+H) ≤ L) ↔
      (freezePath t v t ∈ Z ∧ freezePath H (fun i => v (t+i)) ∈ B ∧
      volume.real (openSearchHistory (freezePath t v) t ∩ openSearchHistory (freezePath H (fun i => v (t+i))) H) ≤ L)
    simp only [frozen,hprefix,cutOverlap,Nat.add_sub_cancel_left,freezePath,min_self]
  rw [poissonGreedyLaw,Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable x) mE,eq,
    deterministic_cut_likelihood hp hd x t H mC]
  let f (v : Path d) := Z.indicator (fun z => law z B) (v t)
  have mf : Measurable f := ((measurable_fresh_event hp mB).indicator mZ).comp (measurable_pi_apply t)
  calc
    _ ≤ ∫⁻ v, M*f v ∂(law x).map (freezePath t) := by
      apply lintegral_mono
      intro v
      let P := (fun w => (v,w)) ⁻¹' C
      let η := (law (v t)).map (freezePath H)
      change (∫⁻ w in P, cutLikelihood (openSearchHistory v t) H w ∂η) ≤ M*f v
      by_cases hv : v t ∈ Z
      · have cap : ∀ w ∈ P, cutLikelihood (openSearchHistory v t) H w ≤ M := by
          intro w hw
          apply (indicator_le_self ..).trans
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hw.2.2)
        have mP := mC.preimage (measurable_const (a := v) |>.prodMk measurable_id)
        have bound := setLIntegral_mono' (μ := η) mP cap
        have hPB : P ⊆ B := fun _ h => h.2.1
        have hη : η B = law (v t) B := by
          rw [show η B = law (v t) ((freezePath H) ⁻¹' B) from Measure.map_apply (measurable_freezePath H) mB]
          exact congrArg _ (Set.ext hprefix)
        change (∫⁻ w in P, cutLikelihood (openSearchHistory v t) H w ∂η) ≤ ∫⁻ _w in P, M ∂η at bound
        rw [lintegral_const,Measure.restrict_apply_univ] at bound
        simpa only [f,indicator_of_mem hv] using
          bound.trans (mul_le_mul_right ((measure_mono hPB).trans_eq hη) M)
      · have hem : P = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hw => hv hw.1
        simp only [hem,Measure.restrict_empty,lintegral_zero_measure,zero_le]
    _ = M*∫⁻ v, f v ∂law x := by
      rw [lintegral_const_mul _ mf,lintegral_map mf (measurable_freezePath t)]
      simp only [f,freezePath,min_self]

end Capacity.Paper62
