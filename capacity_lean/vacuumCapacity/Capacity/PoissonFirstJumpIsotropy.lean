import Capacity.PoissonEndpointBound
import Capacity.PoissonLawUniqueness
import Capacity.PoissonNoTies
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Spatial orthogonal invariance of the original first-jump law. The
lexicographic rule need not commute with rotations on configurations with
ties; the almost-sure no-ties theorem, derived from the count laws, removes
that obstruction. No isotropy assumption is imposed on the model. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric

namespace Capacity

theorem LocallyFiniteConfiguration.linearIsometry {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) (T : Space d ≃ₗᵢ[ℝ] Space d) :
    LocallyFiniteConfiguration (T '' S) := by
  intro u r
  have heq : (T '' S) ∩ closedBall u r = T '' (S ∩ closedBall (T.symm u) r) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hb⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      simpa only [mem_closedBall, ← T.dist_map x (T.symm u), T.apply_symm_apply] using hb
    · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      simpa only [mem_closedBall, ← T.dist_map x (T.symm u), T.apply_symm_apply] using hb
  rw [heq]
  exact (hS (T.symm u) r).image T

def isometryConfiguration {d : ℕ} (T : Space d ≃ₗᵢ[ℝ] Space d)
    (q : Configuration d) : Configuration d :=
  ⟨T '' q.1, q.2.linearIsometry T⟩

def isometryWindowPreimage {d : ℕ} (T : Space d ≃ₗᵢ[ℝ] Space d)
    (E : PoissonWindow d) : PoissonWindow d :=
  ⟨T ⁻¹' E.1, E.2.1.preimage T.continuous.measurable, by
    obtain ⟨r, hr⟩ := E.2.2.subset_closedBall (0 : Space d)
    apply (isBounded_closedBall (x := (0 : Space d)) (r := r)).subset
    intro y hy
    simpa only [mem_closedBall, dist_zero_right, T.norm_map] using hr hy⟩

theorem configurationCount_isometry {d : ℕ} (T : Space d ≃ₗᵢ[ℝ] Space d)
    (E : PoissonWindow d) (q : Configuration d) :
    configurationCount E (isometryConfiguration T q) =
      configurationCount (isometryWindowPreimage T E) q := by
  change ((T '' q.1) ∩ E.1).ncard = (q.1 ∩ (T ⁻¹' E.1)).ncard
  rw [← image_inter_preimage, ncard_image_of_injective _ T.injective]

theorem poissonWindowRate_isometryWindowPreimage {d : ℕ}
    (T : Space d ≃ₗᵢ[ℝ] Space d) (E : PoissonWindow d) :
    poissonWindowRate (isometryWindowPreimage T E) = poissonWindowRate E := by
  unfold poissonWindowRate isometryWindowPreimage
  change (volume (T ⁻¹' E.1)).toNNReal = (volume E.1).toNNReal
  rw [T.measurePreserving.measure_preimage E.2.1.nullMeasurableSet]

theorem UnitPoissonCountLaw.linearIsometry {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (T : Space d ≃ₗᵢ[ℝ] Space d) :
    UnitPoissonCountLaw μ (fun ω => isometryConfiguration T (config ω)) := by
  constructor
  · intro E
    simpa only [configurationCount_isometry, poissonWindowRate_isometryWindowPreimage] using
      hProcess.count_law (isometryWindowPreimage T E)
  · intro n E hE
    have hdisj : Pairwise (fun i j =>
        Disjoint (isometryWindowPreimage T (E i)).1 (isometryWindowPreimage T (E j)).1) :=
      fun _ _ hij => (hE hij).preimage T
    simpa only [configurationCount_isometry] using
      hProcess.independent_counts n (fun i => isometryWindowPreimage T (E i)) hdisj

/-- Equivariance at the first jump when nearest radii are distinct. This is
not asserted for the lexicographic selection on configurations with ties. -/
theorem first_greedy_jump_linearIsometry {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) (hi : S.Infinite)
    (ht : Set.InjOn (dist (0 : Space d)) S) (T : Space d ≃ₗᵢ[ℝ] Space d) :
    greedyPath (T '' S) 0 1 = T (greedyPath S 0 1) := by
  classical
  change nearestUnvisited (T '' S) 0 {0} = T (nearestUnvisited S 0 {0})
  let x := nearestUnvisited S 0 {0}
  let y := nearestUnvisited (T '' S) 0 {0}
  have hx := nearestUnvisited_spec hS hi (0 : Space d) {0}
  have hy := nearestUnvisited_spec (hS.linearIsometry T)
    (hi.image T.injective.injOn) (0 : Space d) {0}
  obtain ⟨w, hw, hwT⟩ := hy.1.1
  have hw0 : w ∉ ({(0 : Space d)} : Finset (Space d)) := by
    intro hwzero
    have hwzero' : w = 0 := by simpa using hwzero
    apply hy.1.2
    simpa only [hwzero', map_zero, Finset.mem_coe, Finset.mem_singleton] using hwT.symm
  have hTx : T x ∈ (T '' S) \ ({(0 : Space d)} : Finset (Space d)) := by
    refine ⟨⟨x, hx.1.1, rfl⟩, ?_⟩
    intro hzero
    have hxzero : x = 0 := T.injective (by
      simpa only [map_zero, Finset.mem_coe, Finset.mem_singleton] using hzero)
    exact hx.1.2 (by simpa only [Finset.mem_coe, Finset.mem_singleton] using hxzero)
  have hdist : dist (0 : Space d) w = dist 0 x := by
    apply le_antisymm
    · have hm := hy.2 (T x) hTx
      rw [← hwT, ← T.map_zero, T.dist_map, T.dist_map] at hm
      exact hm
    · exact hx.2 w ⟨hw, hw0⟩
  have hwx : w = x := ht hw hx.1.1 hdist
  exact hwT.symm.trans (congrArg T hwx)

/-- Full spatial isotropy, derived only from the defining Poisson count law
and positive dimension. In particular this includes reflection symmetry. -/
theorem UnitPoissonCountLaw.firstJumpLaw_isometry {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (T : Space d ≃ₗᵢ[ℝ] Space d) :
    (poissonFirstJumpLaw μ config).map T = poissonFirstJumpLaw μ config := by
  have hm : AEMeasurable (fun ω => greedyPath (config ω).1 0 1) μ :=
    (measurable_pi_apply 1).comp_aemeasurable (hProcess.greedyPath_aemeasurable 0)
  have heq : (fun ω => greedyPath (isometryConfiguration T (config ω)).1 0 1) =ᵐ[μ]
      (fun ω => T (greedyPath (config ω).1 0 1)) := by
    filter_upwards [hProcess.ae_infinite hd, hProcess.radial_injective_ae hd 0] with ω hi ht
    exact first_greedy_jump_linearIsometry (config ω).2 hi (ht 0 (mem_insert _ _)) T
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply T.continuous.measurable hE, poissonFirstJumpLaw,
    Measure.map_apply_of_aemeasurable hm (hE.preimage T.continuous.measurable),
    Measure.map_apply_of_aemeasurable hm hE]
  calc
    _ = μ {ω | greedyPath (isometryConfiguration T (config ω)).1 0 1 ∈ E} := by
      exact measure_congr (heq.fun_comp (fun y => y ∈ E)).symm
    _ = μ {ω | greedyPath (config ω).1 0 1 ∈ E} := by
      exact (hProcess.linearIsometry T).configuration_event_probability_eq hProcess
        (hE.preimage ((measurable_pi_apply 1).comp
          (measurable_greedyPath measurable_id measurable_const)))

end Capacity
