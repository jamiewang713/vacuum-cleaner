import Capacity.DemonSampledRun
import Capacity.TruncatedIsotropicMoments
import Capacity.Section4Moments928

/-! The fresh walk on a deterministic interval of relative Poisson proposals,
and the join across two consecutive intervals, as in Section 1. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The first search uses proposal number `a`, translated to the current tip. -/
def intervalPath (config : Ω → Configuration d) (a : ℕ) (ω : ℕ → Ω) : Path d :=
  Demon.samplePath config (Demon.stay univ Unit) 0 (Demon.initialObservation () 0)
    (fun j => ω (a + j))

theorem measurable_intervalPath {config : Ω → Configuration d} (hc : Measurable config)
    (a : ℕ) : Measurable (intervalPath config a) :=
  (Demon.measurable_samplePath hc _ MeasurableSet.univ _ _).comp
    (measurable_pi_lambda _ (fun j => measurable_pi_apply (a + j)))

theorem intervalPath_law {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (a : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (intervalPath config a) =
      poissonGreedyLaw μ config 0 := by
  let shift (ω : ℕ → Ω) (j : ℕ) := ω (a + j)
  have hs : Measurable shift := measurable_pi_lambda _ (fun j => measurable_pi_apply (a+j))
  have hm := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ)
    (show Function.Injective (a + ·) from fun _ _ => Nat.add_left_cancel)
  change (Measure.infinitePi _).map (Demon.samplePath config _ 0 _ ∘ shift) = _
  rw [← Measure.map_map (Demon.measurable_samplePath hc _ MeasurableSet.univ _ _) hs, hm]
  exact hProcess.demon_sample_reference_law hc hd MeasurableSet.univ 0

/-- Endpoint for the half-open interval of proposals `[a,a+n)`. -/
def intervalEndpoint (config : Ω → Configuration d) (a n : ℕ) (ω : ℕ → Ω) : Space d :=
  intervalPath config a ω n

omit [MeasurableSpace Ω] in
theorem intervalEndpoint_congr (config : Ω → Configuration d) (a n : ℕ) {ω η : ℕ → Ω}
    (h : ∀ j < n, ω (a+j) = η (a+j)) :
    intervalEndpoint config a n ω = intervalEndpoint config a n η := by
  unfold intervalEndpoint intervalPath Demon.samplePath
  simp only [Demon.commonStepRun_eq_noiseRun]
  exact congrArg (fun o : Unit × Demon.Record d => o.2.2 (0+n))
    (noiseRun_congr _ _ n h)

/-- The endpoints from two disjoint intervals depend on independent coordinates. -/
theorem intervalEndpoint_indep {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hc : Measurable config) (a n b m : ℕ)
    (hdis : Disjoint (Finset.Ico a (a+n)) (Finset.Ico b (b+m))) :
    IndepFun (intervalEndpoint config a n) (intervalEndpoint config b m)
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let fill (s : Finset ℕ) (x : s → Ω) (k : ℕ) : Ω :=
    if hk : k ∈ s then x ⟨k, hk⟩ else Classical.ofNonempty
  have hfill (s : Finset ℕ) : Measurable (fill s) := by
    apply measurable_pi_lambda
    intro k
    by_cases hk : k ∈ s
    · simpa only [fill, dif_pos hk] using (measurable_pi_apply (⟨k, hk⟩ : s) :
        Measurable (fun x : s → Ω => x ⟨k, hk⟩))
    · simpa only [fill, dif_neg hk] using
        (measurable_const : Measurable (fun _ : s → Ω => (Classical.ofNonempty : Ω)))
  let endpoint (c l : ℕ) := intervalEndpoint config c l ∘ fill (Finset.Ico c (c+l))
  have hm (c l : ℕ) : Measurable (endpoint c l) :=
    ((measurable_pi_apply l).comp (measurable_intervalPath hc c)).comp (hfill _)
  have heq (c l : ℕ) : (fun ω : ℕ → Ω =>
      endpoint c l (fun i : Finset.Ico c (c+l) => ω i)) = intervalEndpoint config c l := by
    funext ω
    apply intervalEndpoint_congr
    intro j hj
    have hk : c + j ∈ Finset.Ico c (c+l) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp [fill, hk]
  have hi : iIndepFun (fun k (ω : ℕ → Ω) => ω k) (Measure.infinitePi (fun _ : ℕ => μ)) :=
    iIndepFun_infinitePi (X := fun _ (x : Ω) => x) (fun _ => measurable_id)
  simpa only [Function.comp_def, heq] using
    (hi.indepFun_finset _ _ hdis (fun k => measurable_pi_apply k)).comp (hm a n) (hm b m)

/-- The full walk and both fresh pieces use the same indexed proposals. -/
def intervalJoin (config : Ω → Configuration d) (a n m : ℕ) (ω : ℕ → Ω) : Space d :=
  intervalEndpoint config a (n+m) ω - intervalEndpoint config a n ω -
    intervalEndpoint config (a+n) m ω

theorem intervalEndpoint_integrable_centered {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (a n : ℕ) :
    Integrable (intervalEndpoint config a n) (Measure.infinitePi (fun _ : ℕ => μ)) ∧
    (∫ ω, intervalEndpoint config a n ω ∂Measure.infinitePi (fun _ : ℕ => μ)) = 0 := by
  let ν := poissonGreedyLaw μ config 0
  let : IsProbabilityMeasure ν := hProcess.greedyLaw_isProbabilityMeasure 0
  let ev (w : Path d) := w n
  have hm : Measurable ev := measurable_pi_apply n
  have hstart := hProcess.greedyLaw_starts_ae (0 : Space d)
  have hInt : Integrable ev ν := by
    cases n with
    | zero =>
      apply (integrable_const (0 : Space d)).congr
      filter_upwards [hstart] with w hw using hw.symm
    | succ k =>
      have hsq := Draft928.UnitPoissonCountLaw.cleaner_second_displacement_integrable
        hProcess hc hd 0 (k+1) (Nat.succ_pos _)
      apply ((integrable_const (1 : ℝ) (μ := ν)).add hsq).mono' hm.aestronglyMeasurable
      filter_upwards [hstart] with w hw
      change ‖w (k+1)‖ ≤ 1 + dist (w (k+1)) (w 0) ^ 2
      rw [hw, dist_zero_right]
      nlinarith [sq_nonneg (‖w (k+1)‖ - 1)]
  have hpath : HasLaw (intervalPath config a) ν (Measure.infinitePi (fun _ : ℕ => μ)) :=
    ⟨(measurable_intervalPath hc a).aemeasurable, intervalPath_law hProcess hc hd a⟩
  refine ⟨(hpath.map_eq ▸ hInt : Integrable ev _).comp_aemeasurable hpath.aemeasurable, ?_⟩
  change (∫ ω, (ev ∘ intervalPath config a) ω ∂_) = 0
  rw [hpath.integral_comp hm.aestronglyMeasurable]
  let T := (LinearIsometryEquiv.neg ℝ : Space d ≃ₗᵢ[ℝ] Space d)
  have hiso : ν.map (fun w n => T (w n)) = ν := by
    simpa [ν] using hProcess.poissonGreedyLaw_isometry hd T 0
  have hneg := integral_map (μ := ν) (show Measurable (fun w : Path d => fun n => T (w n))
    by fun_prop).aemeasurable (f := ev) hm.aestronglyMeasurable
  rw [hiso] at hneg
  change (∫ w, ev w ∂ν) = ∫ w, -ev w ∂ν at hneg
  rw [integral_neg] at hneg
  ext i
  have hi := congrArg (fun y : Space d => y i) hneg
  change (∫ w, ev w ∂ν) i = -(∫ w, ev w ∂ν) i at hi
  change (∫ w, ev w ∂ν) i = 0
  linarith

/-- The join has a finite first moment and vanishing vector mean. -/
theorem intervalJoin_centered {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (a n m : ℕ) :
    Integrable (intervalJoin config a n m) (Measure.infinitePi (fun _ : ℕ => μ)) ∧
    (∫ ω, intervalJoin config a n m ω ∂Measure.infinitePi (fun _ : ℕ => μ)) = 0 := by
  obtain ⟨hfull, h₁⟩ := intervalEndpoint_integrable_centered hProcess hc hd a (n+m)
  obtain ⟨hleft, h₂⟩ := intervalEndpoint_integrable_centered hProcess hc hd a n
  obtain ⟨hright, h₃⟩ := intervalEndpoint_integrable_centered hProcess hc hd (a+n) m
  refine ⟨(hfull.sub hleft).sub hright, ?_⟩
  exact (integral_sub (hfull.sub hleft) hright).trans (by
    rw [show (∫ ω, (intervalEndpoint config a (n+m) - intervalEndpoint config a n) ω
          ∂Measure.infinitePi (fun _ : ℕ => μ)) = _ from integral_sub hfull hleft,
      h₁, h₂, h₃, sub_zero, sub_zero])

end Capacity.Paper62
