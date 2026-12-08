import Paper62.HeavyBallLastCut
import Paper62.BufferedLastCutEvents

/-! Decomposing the buffered source route of Proposition 6.3 at the last visit,
with the distinct entrance clock of each retained cube. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Paper62

/-- Absolute-time tests on the fresh path from the stopped history. The search at time
i runs from landing i-1 to landing i. -/
def heavyBallSourceRoute {d : ℕ} (D U Q A : Set (Space d)) (x : Space d) (s ℓ : ℝ)
    (e : ℕ → ℝ) (tstar m H : ℕ) : Set (Path d) :=
  {V | (∀ i≤tstar, V i ∈ ball x (1.5*s) ∧ dist (V i) (V (i+1)) ≤ ℓ/100) ∧
    (∀ i ∈ Ioc tstar (tstar+H), V i ∉ cthickening (max ℓ (5+e i)) A) ∧
    (∀ i ∈ Ioc 0 (tstar+H), ball (V (i-1)) (dist (V (i-1)) (V i)) ⊆ (cthickening (5+3*e i) Dᶜ)ᶜ) ∧
    (∀ i ∈ Icc ((m+1)/2) (tstar+H), V i ∉ cthickening (5+e i) Q) ∧
    (∀ i ∈ Icc ((2*H+4)/5) (tstar+H), V i ∉ cthickening (5+e i) Uᶜ)}

theorem measurableSet_heavyBallSourceRoute {d : ℕ} (D U Q A : Set (Space d)) (x : Space d) (s ℓ : ℝ)
    (e : ℕ → ℝ) (tstar m H : ℕ) : MeasurableSet (heavyBallSourceRoute D U Q A x s ℓ e tstar m H) := by
  simp only [heavyBallSourceRoute,ofPred_and,ofPred_forall]
  repeat' apply MeasurableSet.inter
  all_goals apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro _
  · exact (measurableSet_ball.preimage (measurable_pi_apply i)).inter
      (measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply (i+1))) measurable_const)
  · exact (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply i)).compl
  · exact measurable_search_within (X:=Path d) (d:=d) (a:=fun V => V (i-1)) (b:=fun V => V i)
      (measurable_pi_apply (i-1)) (measurable_pi_apply i) _
  · exact (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply i)).compl
  · exact (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply i)).compl

/-- A successful buffered route either pays the early-cut exception or has a retained
last exit with all the relative-lag conditions from Proposition 6.1. -/
theorem heavy_ball_source_cut_cover {d : ℕ} (hd : 0<d) (D U Q A : Set (Space d)) (ne : A.Nonempty)
    (x : Space d) {s ℓ : ℝ} (lp : 0<ℓ) (width : ℓ≤s) {e : ℕ → ℝ} (mono : Monotone e)
    {q tstar m H : ℕ} (qT : q≤tstar) (hH : 0<H) (early : ∀ j≤tstar, 5+e j≤ℓ)
    (b : GridIndex d → ℕ)
    (clocks : ∀ k ∈ retainedCubeIndices x s ℓ A, b k+(m+1)/2≤m ∧ b k+(2*H+4)/5≤H/2) :
    heavyBallSourceRoute D U Q A x s ℓ e tstar m H ⊆
      {V | ∃ i≤q, V i ∉ cthickening ℓ A} ∪
      ⋃ t ∈ Finset.Icc q tstar, ⋃ k ∈ retainedCubeIndices x s ℓ A,
        bufferedLastCut D U Q A (bufferedCube ℓ k) ℓ e t tstar (b k) m H := by
  rintro V ⟨near,after,search,avoid,spend⟩
  by_cases paid : ∃ i≤q, V i ∉ cthickening ℓ A
  · exact Or.inl paid
  have atq : V q ∈ cthickening ℓ A := by by_contra h; exact paid ⟨q,le_rfl,h⟩
  let I := (Finset.Icc q tstar).filter (fun i => V i ∈ cthickening ℓ A)
  have non : I.Nonempty := ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,qT⟩,atq⟩⟩
  let t := I.max' non
  have sel := Finset.mem_filter.mp (I.max'_mem non)
  have ht : t ∈ Finset.Icc q tstar := sel.1
  have hq := (Finset.mem_Icc.mp ht).1
  have hT := (Finset.mem_Icc.mp ht).2
  have last (i : ℕ) (ti : t < i) (stop : i≤tstar+H) : V i ∉ cthickening ℓ A := by
    by_cases it : i≤tstar
    · intro hi
      exact ti.not_ge (Finset.le_max' I i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,it⟩,hi⟩))
    · exact fun hi => after i ⟨by omega,stop⟩ (cthickening_mono (le_max_left ..) A hi)
  let k := bufferedCubeIndex ℓ (V t)
  have cell := heavy_ball_last_cut_cube hd ne lp width (near t hT).1 sel.2
    (last (t+1) (by omega) (by omega)) (near t hT).2
  have keep : k ∈ retainedCubeIndices x s ℓ A := cell.2.2
  refine Or.inr (mem_iUnion₂.mpr ⟨t,ht,mem_iUnion₂.mpr ⟨k,keep,cell.1,sel.2,fun i hi => last i hi.1 hi.2,?_⟩⟩)
  intro j jp stop
  have horizon : t+j≤tstar+H := by omega
  have ej := mono (Nat.le_add_left j t)
  have lag : 5+e j≤5+e (t+j) := by linarith only [ej]
  have ⟨bm,bh⟩ := clocks k keep
  refine ⟨?_,?_,?_,?_⟩
  · by_cases front : t+j≤tstar
    · exact fun h => last _ (by omega) horizon (cthickening_mono (early j (by omega)) A h)
    · exact fun h => after _ ⟨by omega,horizon⟩
        (cthickening_mono (lag.trans (le_max_right ..)) A h)
  · intro y hy h
    have step := search (t+j) ⟨by omega,horizon⟩
    rw [show t+j-1=t+(j-1) by omega] at step
    exact step hy (cthickening_mono (show 5+3*e j≤5+3*e (t+j) by linarith only [ej]) Dᶜ h)
  · intro clock h
    exact avoid _ ⟨by omega,horizon⟩ (cthickening_mono lag Q h)
  · intro clock h
    exact spend _ ⟨by omega,horizon⟩ (cthickening_mono lag Uᶜ h)

/-- For fixed source start and stopped history the two finite sums bound the route
mass after paying the early exception once. -/
theorem heavy_ball_source_cut_mass {d : ℕ} {P : Measure (Path d)} (hd : 0<d) (D U Q A : Set (Space d))
    (ne : A.Nonempty) (x : Space d) {s ℓ : ℝ} (lp : 0<ℓ) (width : ℓ≤s) {e : ℕ → ℝ} (mono : Monotone e)
    {q tstar m H : ℕ} (qT : q≤tstar) (hH : 0<H) (early : ∀ j≤tstar, 5+e j≤ℓ)
    (b : GridIndex d → ℕ)
    (clocks : ∀ k ∈ retainedCubeIndices x s ℓ A, b k+(m+1)/2≤m ∧ b k+(2*H+4)/5≤H/2) :
    P (heavyBallSourceRoute D U Q A x s ℓ e tstar m H) ≤ P {V | ∃ i≤q, V i ∉ cthickening ℓ A} +
      ∑ t ∈ Finset.Icc q tstar, ∑ k ∈ retainedCubeIndices x s ℓ A,
        P (bufferedLastCut D U Q A (bufferedCube ℓ k) ℓ e t tstar (b k) m H) := by
  apply (measure_mono (heavy_ball_source_cut_cover hd D U Q A ne x lp width mono qT hH early b clocks)).trans
  apply (measure_union_le ..).trans
  refine add_le_add le_rfl ?_
  apply (measure_biUnion_finset_le (μ:=P) _ _).trans
  exact Finset.sum_le_sum fun t _ => measure_biUnion_finset_le ..

/-- Integrate over the actual source region. The same cost for the discarded walks
applies irrespective of the number of retained cuts and cubes. -/
theorem heavy_ball_source_mass {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0<d)
    (D U Q A : Set (Space d)) (ne : A.Nonempty) (x : Space d) {s ℓ : ℝ} (l1 : 1≤ℓ) (width : ℓ≤s)
    {e : ℕ → ℝ} (mono : Monotone e) {q tstar m H : ℕ} (qT : q≤tstar) (hH : 0<H)
    (size : (q:ℝ)*(unitVolumeRadius d*(2*(q:ℝ))^((d:ℝ)⁻¹)) ≤ ℓ-1)
    (early : ∀ j≤tstar, 5+e j≤ℓ) (b : GridIndex d → ℕ)
    (clocks : ∀ k ∈ retainedCubeIndices x s ℓ A, b k+(m+1)/2≤m ∧ b k+(2*H+4)/5≤H/2) :
    let E := cthickening 1 A ∩ ball x s
    let G := fun t k => bufferedLastCut D U Q A (bufferedCube ℓ k) ℓ e t tstar (b k) m H
    (∫⁻ v in E, poissonGreedyLaw μ cfg v (heavyBallSourceRoute D U Q A x s ℓ e tstar m H)) ≤
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)*q)))*volume E +
        ∫⁻ v in E, ∑ t ∈ Finset.Icc q tstar, ∑ k ∈ retainedCubeIndices x s ℓ A,
          poissonGreedyLaw μ cfg v (G t k) := by
  intro E G
  let cost := ENNReal.ofReal (Real.exp (-((1-Real.log 2)*q)))
  let hits (v : Space d) := ∑ t ∈ Finset.Icc q tstar, ∑ k ∈ retainedCubeIndices x s ℓ A,
    poissonGreedyLaw μ cfg v (G t k)
  calc
    _ ≤ ∫⁻ v in E, cost+hits v := by
      apply setLIntegral_mono' (isClosed_cthickening.measurableSet.inter measurableSet_ball)
      intro v hv
      apply (heavy_ball_source_cut_mass hd D U Q A ne x (zero_lt_one.trans_le l1) width mono qT hH early b clocks).trans
      exact add_le_add (heavy_ball_early_discard hp hc hd l1 size hv.1) le_rfl
    _ = _ := by rw [lintegral_add_left measurable_const,setLIntegral_const]

end Capacity.Paper62
