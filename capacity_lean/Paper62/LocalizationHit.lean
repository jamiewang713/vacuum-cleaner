import Paper62.FarSparseHit
import Paper62.SpatialLocalization

/-! Angular contribution to a late visit to the localized history on page 14. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62
variable {d : ℕ}

/-- On the sphere of radius r, use a cover at radius r+1. Its sixth-power
growth consumes six powers in the spherical cap estimate. -/
private theorem localized_sphere_section (hd : 7 ≤ d) (F : Set (Space d)) (v : Space d)
    {K m b r : ℝ} (hK : 0 ≤ K) (hm : 1 ≤ m) (hb : 1 ≤ b) (hr : b ≤ r)
    (cover : ∀ u : ℝ, 1 ≤ u → ∃ S : Finset (Space d),
      F ∩ ball v u ⊆ ⋃ z ∈ S, ball z 1 ∧ (S.card:ℝ) ≤ K*(max m (u+2))^6) :
    volume.toSphere {θ : sphere (0 : Space d) 1 | v+r • θ.1 ∈ F} ≤
      ENNReal.ofReal (K*(4*m)^6*2^(d-1)/b^(d-7))*volume.toSphere (Set.univ : Set (sphere (0 : Space d) 1)) := by
  have rp : 0 < r := by linarith
  obtain ⟨S,sub,card⟩ := cover (r+1) (by linarith)
  let A (z : Space d) := {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ closedBall (z-v) 1}
  have inc : {θ : sphere (0 : Space d) 1 | v+r • θ.1 ∈ F} ⊆ ⋃ z ∈ S, A z := by
    intro θ hθ
    have distv : dist (v+r • θ.1) v = r := by simp [dist_eq_norm,norm_smul,abs_of_pos rp]
    obtain ⟨z,hz,near⟩ := mem_iUnion₂.mp (sub ⟨hθ,mem_ball.mpr (by linarith)⟩)
    have eq : dist (r • θ.1) (z-v) = dist (v+r • θ.1) z := by rw [dist_eq_norm,dist_eq_norm]; congr 1; abel
    refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
    change dist (r • θ.1) (z-v) ≤ 1
    exact eq.trans_le (mem_ball.mp near).le
  have caps (z : Space d) : volume.toSphere (A z) ≤
      ENNReal.ofReal ((2/r)^(d-1))*volume.toSphere (Set.univ : Set (sphere (0 : Space d) 1)) := by
    simpa only [A,mul_one] using far_spherical_cap (by omega : 2 ≤ d) (z-v) rp (by norm_num : (0:ℝ)<1)
  have p : max m (r+1+2) ≤ (4*m)*r := by
    have h₁ := le_mul_of_one_le_left (by linarith : 0 ≤ r) hm
    have h₂ := le_mul_of_one_le_right (by linarith : 0 ≤ m) (hb.trans hr)
    apply max_le <;> linarith
  have hcard : (S.card:ℝ) ≤ K*((4*m)*r)^6 :=
    card.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((by linarith : 0 ≤ m).trans (le_max_left _ _)) p _) hK)
  have ex : r^(d-1) = r^6*r^(d-7) := by rw [← pow_add]; congr 1; omega
  have size : (S.card:ℝ)*(2/r)^(d-1) ≤ K*(4*m)^6*2^(d-1)/b^(d-7) := by
    calc
      _ ≤ K*((4*m)*r)^6*(2/r)^(d-1) := by gcongr
      _ = K*(4*m)^6*2^(d-1)/r^(d-7) := by rw [div_pow,ex,mul_pow]; field_simp
      _ ≤ _ := by gcongr
  apply ((measure_mono inc).trans ((measure_biUnion_finset_le S A).trans (Finset.sum_le_sum (fun z _ => caps z)))).trans
  simp only [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_left _ _
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal size

/-- For the original fresh walk, uniformly in the start and frozen Borel
history, bound the far part of the hit probability at every positive lag. -/
theorem localized_far_endpoint (hd : 7 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (v : Space d)
    (F : Set (Space d)) (hF : MeasurableSet F) {j : ℕ} (hj : 1 ≤ j)
    {K m b : ℝ} (hK : 0 ≤ K) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (cover : ∀ u : ℝ, 1 ≤ u → ∃ S : Finset (Space d), F ∩ ball v u ⊆ ⋃ z ∈ S, ball z 1 ∧
      (S.card:ℝ) ≤ K*(max m (u+2))^6) :
    transitionLaw (poissonGreedyLaw μ cfg) j v (F \ ball v b) ≤
      ENNReal.ofReal (K*(4*m)^6*2^(d-1)/b^(d-7)) := by
  let Q := F \ ball v b
  have hQ := hF.diff (measurableSet_ball (x := v) (ε := b))
  let := hp.greedyLaw_isProbabilityMeasure (0 : Space d)
  let : IsProbabilityMeasure (transitionLaw (poissonGreedyLaw μ cfg) j 0) :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply j).aemeasurable
  change transitionLaw _ _ _ Q ≤ _
  rw [hp.poissonGreedyLaw_eq_translatedFreshLaw, translated_transition_apply _ _ _ hQ]
  apply (hp.transitionLaw_orthogonallyInvariant (by omega) j).measure_le_of_sphere_sections928
    (by omega) (Measure.absolutelyContinuous_of_le (hp.transitionLaw_le_volume928 (by omega) 0 hj))
    (hQ.preimage (measurable_const.add measurable_id))
  intro r hr
  by_cases far : b ≤ r
  · exact (measure_mono (fun θ hθ => (show v+r • θ.1 ∈ Q from hθ).1)).trans
      (localized_sphere_section hd F v hK hm hb far cover)
  · have empty : {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ (fun z => v+z) ⁻¹' Q} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro θ hθ
      apply (show v+r • θ.1 ∈ Q from hθ).2
      simpa [mem_ball,dist_eq_norm,norm_smul,abs_of_pos hr] using lt_of_not_ge far
    change volume.toSphere {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ (fun z => v+z) ⁻¹' Q} ≤ _
    rw [empty,measure_empty]
    exact zero_le

end Capacity.Paper62
