import Paper62.CutoffBlockMoments
import Paper62.CutoffIsotropy

/-! Joint independence and marginal isotropy for a family of fresh blocks. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical Function ENNReal

namespace Capacity.Paper62

/-- Functions of pairwise disjoint finite portions of an independent stream
are jointly independent, for arbitrary measurable functions of those portions. -/
theorem iIndepFun_of_disjoint_innovations {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) [IsProbabilityMeasure ν] (J : ι → Finset ℕ) (hJ : Pairwise (Disjoint on J))
    (X : ι → (ℕ → A) → B) (hm : ∀ i, Measurable (X i))
    (hdep : ∀ i w v, (∀ j ∈ J i, w j = v j) → X i w = X i v) :
    iIndepFun X (Measure.infinitePi fun _ : ℕ => ν) := by
  classical
  let P := Measure.infinitePi fun _ : ℕ => ν
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let Y := fun w (j : S) => X j w
    let C := univ.pi (fun j : S => sets j)
    have hmC : MeasurableSet C := MeasurableSet.univ_pi (fun j => hsets _ (Finset.mem_insert_of_mem j.property))
    have hdis : Disjoint (J i) (S.biUnion J) := by
      apply Finset.disjoint_left.mpr
      intro k hk hk'
      obtain ⟨j,hj,hkj⟩ := Finset.mem_biUnion.mp hk'
      have hij : i ≠ j := fun he => hi (he.symm ▸ hj)
      exact Finset.disjoint_left.mp (hJ hij) hk hkj
    have hind : IndepFun (X i) Y P := indepFun_of_disjoint_innovations ν hdis (hm i)
      (measurable_pi_lambda _ (fun j => hm j)) (hdep i) (by
        intro w v h
        funext j
        exact hdep j w v (fun k hk => h k (Finset.mem_biUnion.mpr ⟨j,j.property,hk⟩)))
    have he : Y ⁻¹' C = ⋂ j ∈ S, X j ⁻¹' sets j := by ext w; simp [Y,C]
    have h := hind.measure_inter_preimage_eq_mul (sets i) C (hsets _ (Finset.mem_insert_self ..)) hmC
    rw [he] at h
    rw [Finset.prod_insert hi, ← ih (fun j hj => hsets _ (Finset.mem_insert_of_mem hj))]
    simpa [P, Finset.set_biInter_insert] using h

/-- The entire family of endpoints from disjoint deterministic intervals is
independent under the shared proposal and fallback-direction law. -/
theorem cutoffBlock_family_independent {d : ℕ} (hd : 0 < d) {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) {config : Ω → Configuration d}
    (hc : Measurable config) (b t : ι → ℕ) (h : Pairwise (Disjoint on (fun i => Finset.Ico (b i) (t i)))) :
    iIndepFun (fun i (w : ℕ → Ω × sphere (0 : Space d) 1) => (cutoffBlockState a config (b i) w (t i)).1)
      (cutoffInnovationLaw hd μ) := by
  let := uniformDirection_probability hd
  exact iIndepFun_of_disjoint_innovations (μ.prod (uniformDirection d)) _ h _
    (fun _ => cutoffBlockState_measurable a hc _ _)
    (fun i _ _ he => congrArg Prod.fst (cutoffBlockState_interval_congr a config he))

theorem cutoffBlock_endpoint_isotropic {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (a : ℝ) {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (hc : Measurable config) (b t : ℕ) :
    OrthogonallyInvariant ((cutoffInnovationLaw hd μ).map
      (fun w => (cutoffBlockState a config b w t).1)) := by
  let := uniformDirection_probability hd
  let π := cutoffInnovationLaw hd μ
  let Y := fun w => (sampledCutoffRun a config (0,∅) w (t-b)).1
  have hY := sampledCutoffRun_tip_measurable a hc (0,∅) MeasurableSet.empty (t-b)
  change OrthogonallyInvariant (π.map (Y ∘ noiseTail b))
  rw [← Measure.map_map hY (measurable_noiseTail b),
    show π.map (noiseTail b) = π from noiseTail_law (μ.prod (uniformDirection d)) b]
  exact cutoff_endpoint_isotropic hd a hp hc (t-b)

/-- Repeatedly joining the next fresh block to the prefix gives the exact
error, also for partitions with blocks of unequal length. -/
theorem cutoff_block_telescope {d : ℕ} {Ω : Type*} (a : ℝ) (config : Ω → Configuration d)
    (t : ℕ → ℕ) (ht : Monotone t) (h₀ : t 0 = 0) (k : ℕ)
    (w : ℕ → Ω × sphere (0 : Space d) 1) :
    (cutoffBlockState a config 0 w (t k)).1 -
        ∑ i ∈ Finset.range k, (cutoffBlockState a config (t i) w (t (i+1))).1 =
      ∑ i ∈ Finset.range k, cutoffJoin a config 0 (t i) (t (i+1)-t i) w := by
  induction k with
  | zero => simp [h₀, cutoffBlockState, sampledCutoffRun, cutoffRun]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    simp only [cutoffJoin, Nat.zero_add, Nat.add_sub_of_le (ht (Nat.le_succ k))]
    abel

/-- Tail bound for the cumulative joining error. No independence among the
successive prefix joins is required. -/
theorem cutoff_block_telescope_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (a : ℝ)
    (config : Ω → Configuration d) (t : ℕ → ℕ) (ht : Monotone t) (h₀ : t 0 = 0) (k : ℕ)
    (P : Measure (ℕ → Ω × sphere (0 : Space d) 1)) (r : ℝ) (ε : ℝ≥0∞)
    (hjoin : ∀ i < k, P {w | r < ‖cutoffJoin a config 0 (t i) (t (i+1)-t i) w‖} ≤ ε) :
    P {w | k*r < ‖(cutoffBlockState a config 0 w (t k)).1 -
        ∑ i ∈ Finset.range k, (cutoffBlockState a config (t i) w (t (i+1))).1‖} ≤ k*ε := by
  let J := fun (i : Fin k) w => cutoffJoin a config 0 (t i) (t (i.val+1)-t i) w
  have hsub : {w | k*r < ‖(cutoffBlockState a config 0 w (t k)).1 -
      ∑ i ∈ Finset.range k, (cutoffBlockState a config (t i) w (t (i+1))).1‖} ⊆
      ⋃ i : Fin k, {w | r < ‖J i w‖} := by
    intro w hw
    by_contra! hn
    have hm (i : Fin k) : ‖J i w‖ ≤ r :=
      le_of_not_gt (fun h => hn (mem_iUnion.mpr ⟨i,h⟩))
    change k*r < ‖(cutoffBlockState a config 0 w (t k)).1 -
      ∑ i ∈ Finset.range k, (cutoffBlockState a config (t i) w (t (i+1))).1‖ at hw
    apply hw.not_ge
    rw [cutoff_block_telescope a config t ht h₀ k w]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range k, r := Finset.sum_le_sum fun i hi => hm ⟨i,Finset.mem_range.mp hi⟩
      _ = _ := by simp
  apply ((measure_mono hsub).trans (measure_iUnion_fintype_le ..)).trans
  calc
    _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum (fun (i : Fin k) _ => hjoin i i.isLt)
    _ = _ := by simp

end Capacity.Paper62
