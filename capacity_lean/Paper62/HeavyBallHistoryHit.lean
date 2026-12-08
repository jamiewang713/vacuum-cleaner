import Paper62.LocalizationHit

/-! The angular estimate for a moving neighborhood of the localized history on page 23. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Paper62

private theorem moving_history_sphere_section {d : ℕ} (hd : 7≤d) (F : Set (Space d)) (v : Space d)
    {K m w b r : ℝ} (hK : 0≤K) (hm : 1≤m) (hw : 0≤w) (hb : 1≤b) (hr : b≤r)
    (cover : ∀ u : ℝ, 1≤u → ∃ S : Finset (Space d), F ∩ ball v u ⊆ ⋃ z ∈ S, ball z 1 ∧
      (S.card:ℝ)≤K*(max m (u+2))^6) :
    volume.toSphere {θ : sphere (0 : Space d) 1 | v+r • θ.1 ∈ cthickening w F} ≤
      ENNReal.ofReal (K*(max m (b+w+3))^6*(2*(w+2)/b)^(d-1))*
        volume.toSphere (univ : Set (sphere (0 : Space d) 1)) := by
  have bp : 0<b := zero_lt_one.trans_le hb
  have rp := bp.trans_le hr
  obtain ⟨S,sub,card⟩ := cover (r+w+1) (by linarith only [rp,hw])
  let A (z : Space d) := {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ closedBall (z-v) (w+2)}
  have inc : {θ : sphere (0 : Space d) 1 | v+r • θ.1 ∈ cthickening w F} ⊆ ⋃ z ∈ S, A z := by
    intro θ hit
    let y := v+r • θ.1
    have distv : dist y v=r := by simp [y,dist_eq_norm,norm_smul,abs_of_pos rp]
    have enlarged : y ∈ thickening (w+1) F := cthickening_subset_thickening' (by linarith only [hw])
      (by linarith : w<w+1) F hit
    obtain ⟨f,hf,near⟩ := mem_thickening_iff.mp enlarged
    have inside : f ∈ ball v (r+w+1) := by
      change dist f v<_
      linarith only [dist_triangle f y v,dist_comm f y,near,distv]
    obtain ⟨z,hz,close⟩ := mem_iUnion₂.mp (sub ⟨hf,inside⟩)
    refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
    change dist (r • θ.1) (z-v) ≤ w+2
    rw [show dist (r • θ.1) (z-v)=dist y z by dsimp [y]; rw [dist_eq_norm,dist_eq_norm]; congr 1; abel]
    linarith only [dist_triangle y f z,near,mem_ball.mp close]
  have caps (z : Space d) : volume.toSphere (A z) ≤ ENNReal.ofReal ((2*(w+2)/r)^(d-1))*
      volume.toSphere (univ : Set (sphere (0 : Space d) 1)) :=
    far_spherical_cap (by omega) (z-v) rp (by linarith only [hw])
  let M := max m (b+w+3)
  have mp : 0<M := lt_of_lt_of_le (zero_lt_one.trans_le hm) (le_max_left ..)
  have grow : max m (r+w+1+2) ≤ M*(r/b) := by
    have ratio : 1≤r/b := (one_le_div bp).mpr hr
    apply max_le
    · exact (le_max_left ..).trans (le_mul_of_one_le_right mp.le ratio)
    · rw [← mul_div_assoc]
      apply (le_div_iff₀ bp).mpr
      have mon := mul_le_mul_of_nonneg_right (le_max_right m (b+w+3)) rp.le
      nlinarith only [mon,mul_le_mul_of_nonneg_right hr (by linarith only [hw] : 0≤w+3)]
  have bound := card.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    ((zero_le_one.trans hm).trans (le_max_left ..)) grow 6) hK)
  have dw : 0≤2*(w+2) := by linarith only [hw]
  have p (x : ℝ) : x^(d-1)=x^6*x^(d-7) := by rw [← pow_add]; congr 1; omega
  have size : (S.card:ℝ)*(2*(w+2)/r)^(d-1) ≤ K*M^6*(2*(w+2)/b)^(d-1) := by
    apply (mul_le_mul_of_nonneg_right bound (pow_nonneg (div_nonneg dw rp.le) _)).trans
    calc
      _ = (K*M^6*(2*(w+2))^(d-1)/b^6)/r^(d-7) := by
        rw [mul_pow,div_pow,div_pow,p r]; field_simp
      _ ≤ (K*M^6*(2*(w+2))^(d-1)/b^6)/b^(d-7) := by gcongr
      _ = _ := by rw [div_pow,p b]; field_simp
  apply ((measure_mono inc).trans ((measure_biUnion_finset_le S A).trans (Finset.sum_le_sum fun z _ => caps z))).trans
  simp only [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_left _ _
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal size

/-- At any positive lag, integrate the angular bound against the isotropic original
Poisson endpoint. The cover is only for F itself. Its moving neighborhood can be wider
than a unit ball. -/
theorem moving_history_far_endpoint {d : ℕ} (hd : 7≤d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (F : Set (Space d)) (v : Space d)
    {j : ℕ} (hj : 1≤j) {K m w b : ℝ} (hK : 0≤K) (hm : 1≤m) (hw : 0≤w) (hb : 1≤b)
    (cover : ∀ u : ℝ, 1≤u → ∃ S : Finset (Space d), F ∩ ball v u ⊆ ⋃ z ∈ S, ball z 1 ∧
      (S.card:ℝ)≤K*(max m (u+2))^6) :
    transitionLaw (poissonGreedyLaw μ cfg) j v (cthickening w F \ ball v b) ≤
      ENNReal.ofReal (K*(max m (b+w+3))^6*(2*(w+2)/b)^(d-1)) := by
  let A := cthickening w F \ ball v b
  have mA : MeasurableSet A := isClosed_cthickening.measurableSet.diff measurableSet_ball
  let := hp.greedyLaw_isProbabilityMeasure (0 : Space d)
  let : IsProbabilityMeasure (transitionLaw (poissonGreedyLaw μ cfg) j 0) :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply j).aemeasurable
  change transitionLaw _ _ _ A ≤ _
  rw [hp.poissonGreedyLaw_eq_translatedFreshLaw,translated_transition_apply _ _ _ mA]
  apply (hp.transitionLaw_orthogonallyInvariant (by omega) j).measure_le_of_sphere_sections928
    (by omega) (Measure.absolutelyContinuous_of_le (hp.transitionLaw_le_volume928 (by omega) 0 hj))
    (mA.preimage (measurable_const.add measurable_id))
  intro r rp
  by_cases far : b≤r
  · exact (measure_mono (fun θ hθ => (show v+r • θ.1 ∈ A from hθ).1)).trans
      (moving_history_sphere_section hd F v hK hm hw hb far cover)
  · have empty : {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ (fun z => v+z) ⁻¹' A} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro θ hθ
      apply (show v+r • θ.1 ∈ A from hθ).2
      simpa [mem_ball,dist_eq_norm,norm_smul,abs_of_pos rp] using lt_of_not_ge far
    change volume.toSphere {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ (fun z => v+z) ⁻¹' A} ≤ _
    rw [empty,measure_empty]
    exact zero_le

end Capacity.Paper62
