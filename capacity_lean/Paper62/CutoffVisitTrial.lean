import Paper62.CutoffOccupation

/-! Apply the single delayed-return estimate on any event observed by a
positive visit time. The past and unused innovations have their actual joint law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

def spliceStream {A : Type*} (t : ℕ) (p : Finset.range t → A) (v : ℕ → A) (i : ℕ) : A :=
  if h : i ∈ Finset.range t then p ⟨i,h⟩ else v (i-t)

private theorem measurable_spliceStream {A : Type*} [MeasurableSpace A] (t : ℕ) :
    Measurable (fun z : (Finset.range t → A) × (ℕ → A) => spliceStream t z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ Finset.range t
  · simpa only [spliceStream, dif_pos h, Function.comp_def] using
      (measurable_pi_apply (X := fun _ : Finset.range t => A) ⟨i,h⟩).comp
      (measurable_fst : Measurable (@Prod.fst (Finset.range t → A) (ℕ → A)))
  · simpa only [spliceStream, dif_neg h, Function.comp_def] using
      (measurable_pi_apply (X := fun _ : ℕ => A) (i-t)).comp
      (measurable_snd : Measurable (@Prod.snd (Finset.range t → A) (ℕ → A)))

private theorem spliceStream_split {A : Type*} (t : ℕ) (w : ℕ → A) :
    spliceStream t (noisePrefix t w) (noiseTail t w) = w := by
  funext i
  by_cases h : i < t
  · simp [spliceStream, h, noisePrefix]
  · simp [spliceStream, h, noiseTail, Nat.add_sub_of_le (Nat.le_of_not_gt h)]

/-- Integrate a uniform bound for the fresh future on a measurable event
of the observed prefix. The test event may involve both past and future. -/
theorem noisePrefix_trial_le {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (t : ℕ) {B E : Set (ℕ → A)} (hB : MeasurableSet[MeasurableSpace.comap (noisePrefix t) inferInstance] B)
    (hE : MeasurableSet E) (δ : ℝ≥0∞) :
    let π := Measure.infinitePi (fun _ : ℕ => ν)
    (∀ w ∈ B, π {v | spliceStream t (noisePrefix t w) v ∈ E} ≤ δ) →
    π (B ∩ E) ≤ δ * π B := by
  intro π hsec
  obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  let T := Prod.fst ⁻¹' C ∩ (fun z : (Finset.range t → A) × (ℕ → A) => spliceStream t z.1 z.2) ⁻¹' E
  have hT : MeasurableSet T := (hC.preimage measurable_fst).inter (hE.preimage (measurable_spliceStream t))
  have he : noisePrefix t ⁻¹' C ∩ E = (fun w => (noisePrefix t w,noiseTail t w)) ⁻¹' T := by
    ext w; change (_ ∈ C ∧ w ∈ E) ↔ (_ ∈ C ∧ spliceStream t _ _ ∈ E)
    rw [spliceStream_split]
  rw [he, ← Measure.map_apply ((measurable_noisePrefix t).prodMk (measurable_noiseTail t)) hT,
    show π.map (fun w => (noisePrefix t w,noiseTail t w)) = (π.map (noisePrefix t)).prod π from
      noisePrefix_tail_joint_law ν t,Measure.prod_apply hT,← Measure.map_apply (measurable_noisePrefix t) hC]
  apply (lintegral_mono (g := C.indicator (fun _ => δ)) _).trans_eq (lintegral_indicator_const hC δ)
  intro p
  by_cases hp : p ∈ C
  · rw [indicator_of_mem hp]
    obtain ⟨b,_⟩ := nonempty_of_measure_ne_zero (μ := ν) (s := univ) (by simp)
    let w := spliceStream t p (fun _ => b)
    have hpre : noisePrefix t w = p := by funext i; simp [noisePrefix,w,spliceStream,i.2]
    have h := hsec w (by change noisePrefix t w ∈ C; rwa [hpre])
    rw [hpre] at h
    exact (measure_mono (fun _ hv => hv.2)).trans h
  · have hempty : (fun v => (p,v)) ⁻¹' T = ∅ := by ext v; simp [T,hp]
    change π ((fun v => (p,v)) ⁻¹' T) ≤ _
    rw [hempty,measure_empty]; exact zero_le

theorem sampledCutoffRun_restart {d : ℕ} {Ω : Type*} (a : ℝ) (config : Ω → Configuration d)
    (s : Space d × Set (Space d)) (w : ℕ → Ω × sphere (0 : Space d) 1) (t j : ℕ) :
    sampledCutoffRun a config s w (t+j) =
      sampledCutoffRun a config (sampledCutoffRun a config s w t) (noiseTail t w) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change cutoffStep a (sampledCutoffRun a config s w (t+j)) _ _ = cutoffStep a _ _ _
    rw [ih]
    rfl

/-- Every measurable prefix event on which the tip visits the ball and the
list is still sparse pays at most one factor of the single-trial bound.
The horizon here is the original absolute time `n`. -/
theorem cutoff_delayed_return_on_prefix {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hc : Measurable config) (H : ℝ)
    (y : Space d) (u : ℝ) (L n t : ℕ) (ht : 0 < t) {δ : ℝ≥0∞}
    {B : Set (ℕ → Ω × sphere (0 : Space d) 1)}
    (hB : MeasurableSet[MeasurableSpace.comap (noisePrefix t) inferInstance] B) :
    let a := unitVolumeRadius d
    let Y := sampledCutoffRun a config
    let π := cutoffInnovationLaw hd μ
    (∀ w ∈ B, sparsePositions a H (fun i => (Y (0,∅) w i).1) t ∧ (Y (0,∅) w t).1 ∈ ball y (u*a)) →
    (∀ s, SparseCutoffState a H s → s.1 ∈ ball y (u*a) → ∀ m ≤ n-1,
      π {v | ∃ j ∈ Finset.Icc L m, (Y s v j).1 ∈ ball y (u*a)} ≤ δ) →
    π (B ∩ {w | ∃ j ∈ Finset.Icc L (n-t), (Y (0,∅) w (t+j)).1 ∈ ball y (u*a)}) ≤ δ * π B := by
  intro a Y π hstart htrial
  let A := Ω × sphere (0 : Space d) 1
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => ν)))
  let ρ := π.map (noisePrefix t)
  obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  obtain ⟨v₀,_⟩ := nonempty_of_measure_ne_zero (μ := ν) (s := univ) (by simp [ν])
  let E := {z : (Finset.range t → A) × (ℕ → A) | z.1 ∈ C ∧
    ∃ j ∈ Finset.Icc L (n-t), (Y (0,∅) (spliceStream t z.1 z.2) (t+j)).1 ∈ ball y (u*a)}
  have hE : MeasurableSet E := by
    have he : E = Prod.fst ⁻¹' C ∩ ⋃ j ∈ Finset.Icc L (n-t),
        {z | (Y (0,∅) (spliceStream t z.1 z.2) (t+j)).1 ∈ ball y (u*a)} := by
      ext z
      constructor
      · rintro ⟨hp,j,hj,hv⟩
        exact ⟨hp,mem_iUnion₂.mpr ⟨j,hj,hv⟩⟩
      · rintro ⟨hp,h⟩
        obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp h
        exact ⟨hp,j,hj,hv⟩
    rw [he]
    refine (hC.preimage measurable_fst).inter (Finset.measurableSet_biUnion _ (fun j _ => ?_))
    apply measurableSet_ball.preimage
    exact (cutoffRun_measurable a 0 MeasurableSet.empty
      (fun k => hc.comp (measurable_fst.comp ((measurable_pi_apply k).comp (measurable_spliceStream t))))
      (fun k => measurable_snd.comp ((measurable_pi_apply k).comp (measurable_spliceStream t))) (t+j)).1
  have hsec (p : Finset.range t → A) :
      π ((fun v => (p,v)) ⁻¹' E) ≤ C.indicator (fun _ => δ) p := by
    by_cases hp : p ∈ C
    · rw [indicator_of_mem hp]
      let w := spliceStream t p (fun _ => v₀)
      have hpref : noisePrefix t w = p := by funext k; simp [noisePrefix,w,spliceStream,k.2]
      have hbp : w ∈ noisePrefix t ⁻¹' C := by simpa [mem_preimage,hpref] using hp
      obtain ⟨hs,hy⟩ := hstart w hbp
      let s := Y (0,∅) w t
      apply (measure_mono (t := {v | ∃ j ∈ Finset.Icc L (n-t), (Y s v j).1 ∈ ball y (u*a)}) _).trans
        (htrial s ⟨0,_,_,t,rfl,hs⟩ hy (n-t) (by omega))
      rintro v ⟨_,j,hj,hv⟩
      have hcut : Y (0,∅) (spliceStream t p v) t = s := cutoffRun_congr a _
        (fun i hi => by simp [spliceStream,w,Finset.mem_range.mpr hi])
        (fun i hi => by simp [spliceStream,w,Finset.mem_range.mpr hi])
      have htail : noiseTail t (spliceStream t p v) = v := by
        funext k; simp [noiseTail,spliceStream]
      refine ⟨j,hj,?_⟩
      change (sampledCutoffRun a config (0,∅) (spliceStream t p v) (t+j)).1 ∈ _ at hv
      rw [sampledCutoffRun_restart, htail] at hv
      exact hcut ▸ hv
    · have hz : (fun v => (p,v)) ⁻¹' E = ∅ := by ext v; simp [E,hp]
      rw [hz, measure_empty]
      exact zero_le
  have hpre : (noisePrefix t ⁻¹' C ∩
      {w | ∃ j ∈ Finset.Icc L (n-t), (Y (0,∅) w (t+j)).1 ∈ ball y (u*a)}) =
      (fun w => (noisePrefix t w,noiseTail t w)) ⁻¹' E := by
    ext w
    change (_ ∧ _) ↔ (noisePrefix t w ∈ C ∧
      ∃ j ∈ Finset.Icc L (n-t), (Y (0,∅) (spliceStream t (noisePrefix t w) (noiseTail t w)) (t+j)).1 ∈ ball y (u*a))
    rw [spliceStream_split]
    rfl
  rw [hpre, ← Measure.map_apply ((measurable_noisePrefix t).prodMk (measurable_noiseTail t)) hE,
    show π.map (fun w => (noisePrefix t w,noiseTail t w)) = ρ.prod π from noisePrefix_tail_joint_law ν t,
    Measure.prod_apply hE, ← Measure.map_apply (measurable_noisePrefix t) hC]
  exact (lintegral_mono hsec).trans_eq (lintegral_indicator_const hC δ)

end Capacity.Paper62
