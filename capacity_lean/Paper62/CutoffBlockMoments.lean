import Paper62.CutoffJoinTail
import Capacity.TruncatedIsotropicMoments

/-! Centering and independence of joins on disjoint innovation intervals. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

theorem indepFun_of_disjoint_innovations {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (ν : Measure A) [IsProbabilityMeasure ν] {s t : Finset ℕ} (hst : Disjoint s t)
    {f : (ℕ → A) → B} {g : (ℕ → A) → C} (hf : Measurable f) (hg : Measurable g)
    (hfs : ∀ w v, (∀ i ∈ s, w i = v i) → f w = f v)
    (hgt : ∀ w v, (∀ i ∈ t, w i = v i) → g w = g v) :
    IndepFun f g (Measure.infinitePi (fun _ : ℕ => ν)) := by
  have : Nonempty A := nonempty_of_isProbabilityMeasure ν
  let fill (I : Finset ℕ) (p : I → A) (k : ℕ) := if h : k ∈ I then p ⟨k,h⟩ else Classical.ofNonempty
  have hm (I : Finset ℕ) : Measurable (fill I) := by
    apply measurable_pi_lambda
    intro k
    by_cases hk : k ∈ I
    · simpa only [fill,dif_pos hk] using (measurable_pi_apply (X := fun _ : I => A) ⟨k,hk⟩)
    · simpa only [fill,dif_neg hk] using (measurable_const (a := (Classical.ofNonempty : A)) :
        Measurable (fun _ : I → A => Classical.ofNonempty))
  have h₁ (w : ℕ → A) : f (fill s (fun i => w i)) = f w :=
    hfs _ _ (fun i hi => by simp [fill,hi])
  have h₂ (w : ℕ → A) : g (fill t (fun i => w i)) = g w :=
    hgt _ _ (fun i hi => by simp [fill,hi])
  have hi : iIndepFun (fun k (w : ℕ → A) => w k) (Measure.infinitePi (fun _ : ℕ => ν)) :=
    iIndepFun_infinitePi (X := fun _ (x : A) => x) (fun _ => measurable_id)
  simpa only [Function.comp_def,h₁,h₂] using
    (hi.indepFun_finset _ _ hst (fun k => measurable_pi_apply k)).comp (hf.comp (hm s)) (hg.comp (hm t))

variable {d : ℕ} {Ω : Type*}
local notation "Stream" => ℕ → Ω × sphere (0 : Space d) 1

theorem cutoffBlockState_interval_congr (a : ℝ) (config : Ω → Configuration d) {b t : ℕ} {w v : Stream}
    (h : ∀ i ∈ Finset.Ico b t, w i = v i) : cutoffBlockState a config b w t = cutoffBlockState a config b v t :=
  cutoffRun_congr a _ (fun k hk => congrArg (fun x : Ω × sphere (0 : Space d) 1 => config x.1)
    (h (b+k) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))) (fun k hk => congrArg Prod.snd
      (h (b+k) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)))

theorem cutoffJoin_interval_congr (a : ℝ) (config : Ω → Configuration d) (s b l : ℕ) {w v : Stream}
    (h : ∀ i ∈ Finset.Ico s (s+b+l), w i = v i) : cutoffJoin a config s b l w = cutoffJoin a config s b l v := by
  unfold cutoffJoin
  rw [cutoffBlockState_interval_congr a config h,
    cutoffBlockState_interval_congr a config (b := s) (t := s+b) (fun i hi =>
      h i (Finset.Ico_subset_Ico le_rfl (by omega) hi)),
    cutoffBlockState_interval_congr a config (b := s+b) (t := s+b+l) (fun i hi =>
      h i (Finset.Ico_subset_Ico (by omega) le_rfl hi))]

theorem cutoffJoin_indep [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hd : 0 < d)
    (a : ℝ) {config : Ω → Configuration d} (hc : Measurable config) (s b l t c r : ℕ)
    (h : Disjoint (Finset.Ico s (s+b+l)) (Finset.Ico t (t+c+r))) :
    IndepFun (cutoffJoin a config s b l) (cutoffJoin a config t c r) (cutoffInnovationLaw hd μ) := by
  let := uniformDirection_probability hd
  exact indepFun_of_disjoint_innovations (μ.prod (uniformDirection d)) h
    (cutoffJoin_measurable a hc s b l) (cutoffJoin_measurable a hc t c r)
    (fun _ _ => cutoffJoin_interval_congr a config s b l) (fun _ _ => cutoffJoin_interval_congr a config t c r)

theorem cutoffBlock_tip_centered [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (s t : ℕ) :
    let π := cutoffInnovationLaw hd μ
    let X := fun w => (cutoffBlockState a config s w t).1
    Integrable X π ∧ ∫ w, X w ∂π = 0 := by
  intro π X
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => ν)))
  have hX := cutoffBlockState_measurable a hc s t
  have hB (w : Stream) : ‖X w‖ ≤ ((t-s : ℕ) : ℝ)*(1.05*a) := by
    have h := cutoffRun_dist_start ha (0,∅) (fun j => config ((noiseTail s w) j).1)
      (fun j => ((noiseTail s w) j).2) (t-s)
    change dist (X w) 0 ≤ _ at h
    simpa only [dist_zero_right] using h
  have hI : Integrable X π := (MemLp.of_bound (p := 1) hX.aestronglyMeasurable _ (ae_of_all _ hB)).integrable le_rfl
  refine ⟨hI,?_⟩
  let Y := fun w => (sampledCutoffRun a config (0,∅) w (t-s)).1
  have hY := sampledCutoffRun_tip_measurable a hc (0,∅) MeasurableSet.empty (t-s)
  have he : π.map X = π.map Y := by
    change π.map (Y ∘ noiseTail s) = _
    rw [← Measure.map_map hY (measurable_noiseTail s),show π.map (noiseTail s) = π from noiseTail_law ν s]
  have hm := isotropic_mean_zero (π.map Y) (cutoff_endpoint_isotropic hd a hp hc (t-s))
  rw [← he] at hm
  exact (integral_map (μ := π) (φ := X) (f := id) hX.aemeasurable
    stronglyMeasurable_id.aestronglyMeasurable).symm.trans hm

theorem cutoffJoin_centered [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (s b l : ℕ) :
    let π := cutoffInnovationLaw hd μ
    Integrable (cutoffJoin a config s b l) π ∧ (∫ w, cutoffJoin a config s b l w ∂π) = 0 := by
  intro π
  obtain ⟨hF,eF⟩ := cutoffBlock_tip_centered hd ha hp hc s (s+b+l)
  obtain ⟨hP,eP⟩ := cutoffBlock_tip_centered hd ha hp hc s (s+b)
  obtain ⟨hS,eS⟩ := cutoffBlock_tip_centered hd ha hp hc (s+b) (s+b+l)
  refine ⟨(hF.sub hP).sub hS,?_⟩
  exact (integral_sub (hF.sub hP) hS).trans (by
    rw [show (∫ w, ((fun v => (cutoffBlockState a config s v (s+b+l)).1) -
      (fun v => (cutoffBlockState a config s v (s+b)).1)) w ∂cutoffInnovationLaw hd μ) = _ from
      integral_sub hF hP,eF,eP,eS,sub_zero,sub_zero])

end Capacity.Paper62
