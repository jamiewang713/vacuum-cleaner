import Paper62.SphericalCaps
import Paper62.SparseOverlap

/-! The angular contribution to a late visit to a sparse prefix in §4.1. -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace Capacity.Paper62

/-- On every sphere of normalized radius at least `s`, count just those old
centers whose balls can intersect that sphere, including repeated visits. -/
theorem far_sparse_sphere_section {d : ℕ} (hd : 5 ≤ d) (W : Path d) {N t : ℕ}
    (ht : t ≤ N) {a H : ℝ} (ha : 0 < a) (hs : sparsePositions a H W N)
    (hc : ∀ i < t, dist (W i) (W (i+1)) ≤ 1.05*a) (x : Space d)
    {s u : ℝ} (hs₂ : 2 ≤ s) (hu : s ≤ u) :
    volume.toSphere {θ : sphere (0 : Space d) 1 | x + (u*a) • θ.1 ∈ openSearchHistory W t} ≤
      ENNReal.ofReal (16*H*(2.1 : ℝ)^(d-1)/s^(d-5)) * volume.toSphere (univ : Set (sphere (0 : Space d) 1)) := by
  have hs₀ : 0 < s := by linarith
  have hu₀ : 0 < u := hs₀.trans_le hu
  let I := (Finset.range t).filter (fun i => dist (W i) x < (u+1.05)*a)
  let A (i : ℕ) := {θ : sphere (0 : Space d) 1 | (u*a) • θ.1 ∈ closedBall (W i - x) (1.05*a)}
  let T := volume.toSphere (univ : Set (sphere (0 : Space d) 1))
  have hcard : (I.card : ℝ) ≤ H*(u+1.05)^4 := by
    apply le_trans _ (hs x (u+1.05) (by linarith))
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_mono (show t ≤ N+1 by omega)))
  have hH : 0 ≤ H := by
    have hb := hs x 1 le_rfl
    simpa using (Nat.cast_nonneg _).trans hb
  have hsub : {θ : sphere (0 : Space d) 1 | x + (u*a) • θ.1 ∈ openSearchHistory W t} ⊆
      ⋃ i ∈ I, A i := by
    intro θ hθ
    rw [mem_ofPred_eq, openSearchHistory_eq_union] at hθ
    obtain ⟨i, hi, hhit⟩ := mem_iUnion₂.mp hθ
    have hdist := (mem_ball.mp hhit).trans_le (hc i (Finset.mem_range.mp hi))
    have hr : dist (x + (u*a) • θ.1) x = u*a := by
      simp [dist_eq_norm, norm_smul, abs_of_pos hu₀, abs_of_pos ha]
    have hnear := dist_triangle (W i) (x + (u*a) • θ.1) x
    rw [dist_comm (W i) (x + (u*a) • θ.1), hr] at hnear
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, by linarith⟩, ?_⟩
    change dist ((u*a) • θ.1) (W i - x) ≤ 1.05*a
    have he : dist ((u*a) • θ.1) (W i - x) = dist (x + (u*a) • θ.1) (W i) := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    exact he.trans_le hdist.le
  have hcap (i : ℕ) : volume.toSphere (A i) ≤ ENNReal.ofReal ((2.1/u)^(d-1)) * T := by
    have h := far_spherical_cap (d := d) (by omega) (W i - x) (mul_pos hu₀ ha)
      (mul_pos (by norm_num : (0 : ℝ) < 1.05) ha)
    have he : 2*(1.05*a)/(u*a) = 2.1/u := by field_simp; ring
    simpa only [he] using h
  have hsum := (measure_mono (μ := volume.toSphere) hsub).trans
    ((measure_biUnion_finset_le I A).trans (Finset.sum_le_sum (fun i _ => hcap i)))
  have hbound : (I.card : ℝ) * (2.1/u)^(d-1) ≤ 16*H*2.1^(d-1)/s^(d-5) := by
    have he : u^(d-1) = u^4 * u^(d-5) := by rw [← pow_add]; congr 1; omega
    calc
      _ ≤ H*(2*u)^4 * (2.1/u)^(d-1) := by
        gcongr
        exact hcard.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) _) hH)
      _ = 16*H*2.1^(d-1)/u^(d-5) := by rw [div_pow, he]; field_simp; ring
      _ ≤ _ := by gcongr
  apply hsum.trans
  simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_left _ T
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal hbound

/-- The actual fresh endpoint law, at every positive lag and every start, has
the stated angular tail outside the centered ball of normalized radius `s`. -/
theorem far_sparse_endpoint_le {d : ℕ} (hd : 5 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (W : Path d) {N t : ℕ} (ht : t ≤ N) {a H : ℝ} (ha : 0 < a)
    (hs : sparsePositions a H W N) (hc : ∀ i < t, dist (W i) (W (i+1)) ≤ 1.05*a)
    (x : Space d) {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs₂ : 2 ≤ s) :
    transitionLaw (poissonGreedyLaw μ config) j x (openSearchHistory W t \ ball x (s*a)) ≤
      ENNReal.ofReal (16*H*(2.1 : ℝ)^(d-1)/s^(d-5)) := by
  let E := openSearchHistory W t \ ball x (s*a)
  have hF : MeasurableSet (openSearchHistory W t) :=
    (measurableSet_openSearchHistory t).preimage (measurable_const.prodMk measurable_id)
  have hE : MeasurableSet E := hF.diff measurableSet_ball
  let := hp.greedyLaw_isProbabilityMeasure (0 : Space d)
  let : IsProbabilityMeasure (transitionLaw (poissonGreedyLaw μ config) j 0) :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply j).aemeasurable
  change transitionLaw _ _ _ E ≤ _
  rw [hp.poissonGreedyLaw_eq_translatedFreshLaw, translated_transition_apply _ _ _ hE]
  apply (hp.transitionLaw_orthogonallyInvariant (by omega) j).measure_le_of_sphere_sections928
    (by omega) (Measure.absolutelyContinuous_of_le (hp.transitionLaw_le_volume928 (by omega) 0 hj))
    (hE.preimage (measurable_const.add measurable_id))
  intro r hr
  have hdist (θ : sphere (0 : Space d) 1) : dist (x + r • θ.1) x = r := by
    simp [dist_eq_norm, norm_smul, abs_of_pos hr]
  by_cases hfar : s*a ≤ r
  · have h := far_sparse_sphere_section hd W ht ha hs hc x hs₂ ((le_div_iff₀ ha).mpr hfar)
    rw [div_mul_cancel₀ r ha.ne'] at h
    exact (measure_mono (fun θ hθ => (show x + r • θ.1 ∈ E from hθ).1)).trans h
  · have he : {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ (fun z => x + z) ⁻¹' E} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro θ hθ
      exact (show x + r • θ.1 ∈ E from hθ).2 (mem_ball.mpr ((hdist θ).trans_lt (lt_of_not_ge hfar)))
    change volume.toSphere {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ (fun z => x + z) ⁻¹' E} ≤ _
    rw [he, measure_empty]
    exact zero_le

end Capacity.Paper62
