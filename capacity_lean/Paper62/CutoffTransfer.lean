import Paper62.CutoffAgreement
import Paper62.IntervalJoin
import Capacity.GreedyTranslation

/-! Pathwise transfer from successful capped queries to the ordinary walk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

variable {d : ℕ}

theorem openSearchHistory_congr {v w : Path d} {j : ℕ} (h : ∀ i ≤ j, v i = w i) :
    openSearchHistory v j = openSearchHistory w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [openSearchHistory, ih (fun i hi => h i (by omega)), h j (by omega), h (j+1) le_rfl]

private theorem openSearchHistory_subset (W : Path d) (j : ℕ) :
    openSearchHistory W j ⊆ pathHistory W j := by
  induction j with
  | zero => exact empty_subset _
  | succ j ih => exact union_subset_union ih (fun _ hz => Or.inr (Or.inr hz))

private def historyBoundary (W : Path d) (j : ℕ) :=
  closure (pathHistory W j) \ openSearchHistory W j

private theorem measurableSet_historyBoundary (j : ℕ) :
    MeasurableSet {p : Path d × Space d | p.2 ∈ historyBoundary p.1 j} := by
  have hm : MeasurableSet {p : Path d × Space d | p.2 ∈ closure (pathHistory p.1 j)} := by
    simpa only [mem_closure_iff_infEDist_zero] using
      measurableSet_eq_fun (continuous_infEDist_pathHistory j).measurable
        (measurable_const (a := (0 : ℝ≥0∞)))
  exact hm.diff (measurableSet_openSearchHistory j)

variable {Ω : Type*} [MeasurableSpace Ω]
local notation "Stream" => ℕ → Ω × sphere (0 : Space d) 1

/-- The fresh proposal misses all boundary points of the observed search
history, simultaneously at every time, even for a run with resets. -/
private theorem cutoff_avoids_historyBoundary {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hd : 0 < d) (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (a : ℝ) :
    let W (w : Stream) (i : ℕ) := (sampledCutoffRun a config (0,∅) w i).1
    ∀ᵐ w ∂cutoffInnovationLaw hd μ, ∀ j : ℕ, ∀ z ∈ (config (w j).1).1,
      W w j + z ∉ historyBoundary (W w) j := by
  intro W
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  have hW (i : ℕ) : Measurable (fun w : Stream => W w i) :=
    (cutoffRun_measurable a 0 MeasurableSet.empty
      (fun k => hc.comp (measurable_fst.comp (measurable_pi_apply k)))
      (fun k => measurable_snd.comp (measurable_pi_apply k)) i).1
  apply ae_all_iff.mpr
  intro j
  let E := {p : Stream × (Ω × sphere (0 : Space d) 1) |
    ∃ z ∈ (config p.2.1).1, W p.1 j + z ∈ historyBoundary (W p.1) j}
  have hE : MeasurableSet E := measurableSet_exists_configuration
    (hc.comp (measurable_fst.comp measurable_snd)) ((measurableSet_historyBoundary j).preimage
      (((measurable_pi_lambda _ hW).comp (measurable_fst.comp measurable_fst)).prodMk
        (((hW j).comp (measurable_fst.comp measurable_fst)).add measurable_snd)))
  have hz : cutoffInnovationLaw hd μ {w | (w,w j) ∈ E} ≤ 0 := by
    apply next_noise_test_le ν j hE
    · intro w v he y
      have h (i : ℕ) (hi : i ≤ j) : W w i = W v i :=
        congrArg Prod.fst (cutoffRun_congr a (0,∅)
          (fun k hk => congrArg (fun z : Ω × sphere (0 : Space d) 1 => config z.1) (he k (by omega)))
          (fun k hk => congrArg Prod.snd (he k (by omega))))
      simp only [E, mem_ofPred_eq, historyBoundary, pathHistory_congr h, openSearchHistory_congr h,
        h j le_rfl]
    · intro w
      let B : PoissonWindow d := ⟨historyBoundary (W w) j,
        (measurableSet_historyBoundary j).preimage (measurable_const.prodMk measurable_id),
        (pathHistory_bounded (W w) j).closure.subset sdiff_subset⟩
      have hB : volume B.1 = 0 := ae_le_set.mp (closedHistory_ae_openSearchHistory hd (W w) j).le
      have hn := ((hp.translate (W w j)).nonvoid_probability_le_volume B).trans_eq hB
      have hsub : {y | (w,y) ∈ E} ⊆ Prod.fst ⁻¹' {ω |
          ¬Disjoint (translateConfiguration (W w j) (config ω)).1 B.1} := by
        rintro y ⟨z,hz,hmem⟩ hdis
        exact Set.disjoint_left.mp hdis ⟨z,hz,rfl⟩ hmem
      exact (measure_mono hsub).trans ((measurePreserving_fst (μ := μ) (ν := uniformDirection d)
        ).measure_preimage_le _ |>.trans hn)
  have hgood : ∀ᵐ w ∂cutoffInnovationLaw hd μ, (w,w j) ∉ E := by
    apply ae_iff.mpr
    simpa only [not_not] using le_zero_iff.mp hz
  filter_upwards [hgood] with w hw
  exact fun z hz h => hw ⟨z,hz,h⟩

/-- With a candidate inside the cap, the relative greedy choice is also
the ordinary absolute greedy choice, including the lexicographic tie rule. -/
private theorem nearest_cutoff_eq {a : ℝ} (x : Space d) (F G : Set (Space d))
    (q : Configuration d) (hFG : ∀ z ∈ q.1, x+z ∈ F ↔ x+z ∈ G)
    (hne : (cutoffCandidates a x F q).1.Nonempty) :
    nearestUnvisited ((translateConfiguration x q).1 \ G) x ∅ =
      x + nearestUnvisited (cutoffCandidates a x F q).1 0 ∅ := by
  let K := cutoffCandidates a x F q
  let z := nearestUnvisited K.1 0 ∅
  have h := nearestUnvisited_isGreedyChoice K.2 0 ∅ (by simpa using hne)
  have hz : z ∈ K.1 := h.1.1
  have ht : IsGreedyChoice ((fun v => x+v) '' K.1) x ∅ (x+z) := by
    simpa using h.translate x
  apply nearestUnvisited_eq_of_isGreedyChoice ((translateConfiguration x q).2.mono sdiff_subset)
  refine ⟨⟨⟨⟨z,hz.1,rfl⟩, fun hG => hz.2.2 ((hFG z hz.1).mpr hG)⟩,by simp⟩,?_⟩
  rintro _ ⟨⟨⟨v,hv,rfl⟩,hvG⟩,hvis⟩
  by_cases hr : ‖v‖ ≤ 1.05*a
  · exact ht.2 _ ⟨⟨v,⟨hv,hr, fun hvF => hvG ((hFG v hv).mp hvF)⟩,rfl⟩,hvis⟩
  · have hlt : dist x (x+z) < dist x (x+v) := by
      simpa [dist_comm x, dist_eq_norm] using hz.2.1.trans_lt (lt_of_not_ge hr)
    exact ⟨hlt.le,fun he => (hlt.ne he).elim⟩

/-- A single probability-one event works for every horizon. If the first
`n` queries succeed, the ordinary and cutoff positions agree at time `n`. -/
theorem ordinary_eq_cutoff_until_reset {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hd : 0 < d) (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (a : ℝ) :
    let Y := sampledCutoffRun a config (0,∅)
    ∀ᵐ w ∂cutoffInnovationLaw hd μ, ∀ n : ℕ,
      (∀ j < n, (cutoffCandidates a (Y w j).1 (Y w j).2 (config (w j).1)).1.Nonempty) →
      intervalPath config 0 (fun j => (w j).1) n = (Y w n).1 := by
  intro Y
  filter_upwards [cutoff_avoids_historyBoundary hd hp hc a] with w hw
  let W (i : ℕ) := (Y w i).1
  let π := Demon.stay (univ : Set (Space d)) Unit
  let Q (j : ℕ) := config (w j).1
  let O := Demon.commonStepRun π 0 (Demon.initialObservation () 0) Q
  have hinv (n : ℕ) (hs : ∀ j < n, (cutoffCandidates a (W j) (Y w j).2 (Q j)).1.Nonempty) :
      (O n).2.2 n = W n ∧ Demon.history (O n).2 n = pathHistory W n ∧
      (Y w n).2 = openSearchHistory W n := by
    induction n with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ j ih =>
      obtain ⟨htip,hG,hF⟩ := ih (fun k hk => hs k (by omega))
      have hne := hs j (by omega)
      have he : ∀ z ∈ (Q j).1, W j+z ∈ (Y w j).2 ↔ W j+z ∈ closure (Demon.history (O j).2 j) := by
        intro z hz
        rw [hG,hF]
        exact ⟨fun h => subset_closure (openSearchHistory_subset W j h),
          fun h => by_contra (fun hn => hw j z hz ⟨h,hn⟩)⟩
      let z := nearestUnvisited (cutoffCandidates a (W j) (Y w j).2 (Q j)).1 0 ∅
      have hstep : Y w (j+1) = (W j+z,(Y w j).2 ∪ ball (W j) ‖z‖) := by
        change cutoffStep a (Y w j) (Q j) (w j).2 = _
        simp only [cutoffStep, show (Y w j).1 = W j from rfl, if_pos hne, z]
      have hW : W (j+1) = W j+z := congrArg Prod.fst hstep
      have hO : O (j+1) = Demon.resampledStep π j
          (O j,translateConfiguration ((O j).2.2 j) (Q j)) := by
        simp [O,Demon.commonStepRun,Demon.commonStep]
      have hcenter : Demon.center π j (O j).1 (O j).2 = W j :=
        (Demon.center_inside π j _ _ (mem_univ _)).trans htip
      have htip' : (O (j+1)).2.2 (j+1) = W (j+1) := by
        rw [hO,Demon.resampledStep_endpoint,Demon.next_exterior,hcenter,htip,hW]
        exact nearest_cutoff_eq (W j) _ _ (Q j) he hne
      refine ⟨htip',?_,?_⟩
      · have hh := Demon.resampledStep_history π j (O j) (translateConfiguration ((O j).2.2 j) (Q j))
        rw [← hO,htip',hcenter,hG] at hh
        exact hh
      · rw [hstep,openSearchHistory,hF,hW]
        simp [dist_eq_norm]
  intro n hn
  have he := (hinv n hn).1
  simpa only [intervalPath, Demon.samplePath, Nat.zero_add, O, π, Q, W] using he

/-- Projecting away the auxiliary directions gives the original Poisson
greedy path law on the common probability space. -/
theorem ordinary_cutoff_stream_law {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hd : 0 < d) (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (b : ℕ) :
    (cutoffInnovationLaw hd μ).map (fun w => intervalPath config b (fun j => (w j).1)) =
      poissonGreedyLaw μ config 0 := by
  let := uniformDirection_probability hd
  let f (w : Stream) (j : ℕ) := (w j).1
  have hf : Measurable f := measurable_pi_lambda _ (fun j => measurable_fst.comp (measurable_pi_apply j))
  have hm : (cutoffInnovationLaw hd μ).map f = Measure.infinitePi (fun _ : ℕ => μ) := by
    simpa [f,cutoffInnovationLaw] using Measure.infinitePi_map_pi
      (fun _ : ℕ => μ.prod (uniformDirection d)) (f := fun _ => Prod.fst) (fun _ => measurable_fst)
  change (cutoffInnovationLaw hd μ).map (intervalPath config b ∘ f) = _
  rw [← Measure.map_map (measurable_intervalPath hc b) hf, hm, intervalPath_law hp hc hd]

end Capacity.Paper62
