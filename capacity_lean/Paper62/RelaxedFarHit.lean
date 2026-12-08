import Paper62.RelaxedRestartGeometry
import Paper62.LocalizationHit

/-! The angular estimate for a fresh endpoint after an all-scale relaxed landing. -/
noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal Classical
namespace Capacity.Paper62
variable {d : ℕ}

theorem relaxed_history_unit_cover (hd : 0 < d) (W : Path d) (n : ℕ) (w : Space d) {s₀ : ℝ}
    (relaxed : ∀ s, s₀ ≤ s → protectedMass univ (freeQuery W) n (ball w s) ≤ ENNReal.ofReal (s^6)) (u : ℝ) :
    ∃ S : Finset (Space d), protectedHistory univ (freeQuery W) n ∩ ball w u ⊆ ⋃ z ∈ S, ball z 1 ∧
      (S.card:ℝ) ≤ (Real.sqrt d)^d * (max s₀ (u+2))^6 := by
  let F := protectedHistory univ (freeQuery W) n
  let r := max s₀ (u+2)
  have margin (x) (hx : x ∈ F ∩ ball w u) : ball x (1/2) ⊆ ball w r := by
    intro z hz
    exact mem_ball.mpr ((dist_triangle z x w).trans_lt (by linarith [mem_ball.mp hz,mem_ball.mp hx.2,le_max_right s₀ (u+2)]))
  obtain ⟨G,_,cover,size⟩ := unit_cover_of_thickened_volume hd F (F ∩ ball w u) (ball w r)
    inter_subset_left margin isBounded_ball
  have vol : volume (cthickening 1 F ∩ ball w r) ≤ ENNReal.ofReal (r^6) :=
    (le_add_right le_rfl : _ ≤ protectedMass univ (freeQuery W) n (ball w r)).trans (relaxed r (le_max_left ..))
  exact ⟨G,cover,size.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) vol) (by positivity))⟩

/-- At each lag the near term is exactly the ordinary small-ball probability.
Earlier H1 controls this term at the fourth root of the lag. -/
theorem relaxed_fresh_endpoint_hit (hd : 7 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (W : Path d) (n : ℕ) (w : Space d)
    {s₀ b : ℝ} (hs : 1 ≤ s₀) (hb : 1 ≤ b) (relaxed : ∀ s, s₀ ≤ s →
      protectedMass univ (freeQuery W) n (ball w s) ≤ ENNReal.ofReal (s^6)) {j : ℕ} (hj : 1 ≤ j) :
    transitionLaw (poissonGreedyLaw μ cfg) j w (protectedHistory univ (freeQuery W) n) ≤
      transitionLaw (poissonGreedyLaw μ cfg) j w (ball w b) +
      ENNReal.ofReal ((Real.sqrt d)^d*(4*s₀)^6*2^(d-1)/b^(d-7)) := by
  let F := protectedHistory univ (freeQuery W) n
  have mF : MeasurableSet F := by
    rw [show F = completedSweep univ (fun i : Fin n => freeQuery W i) from (completedSweep_eq_protectedHistory ..).symm]
    exact (isClosed_completedSweep ..).measurableSet
  have far := localized_far_endpoint hd hp w F mF hj (by positivity : 0 ≤ (Real.sqrt d)^d) hs hb
    (fun u _ => relaxed_history_unit_cover (by omega) W n w relaxed u)
  have sub : F ⊆ ball w b ∪ (F \ ball w b) := fun x hx => by
    by_cases h : x ∈ ball w b
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  exact (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add le_rfl far))

theorem covered_late_hit_of_h1 (hd : 7 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (F : Set (Space d)) (mF : MeasurableSet F) (w : Space d)
    {s₀ : ℝ} (hs : 1 ≤ s₀) (cover : ∀ u : ℝ, 1≤u → ∃ S : Finset (Space d), F ∩ ball w u ⊆ ⋃ z∈S, ball z 1 ∧
      (S.card:ℝ)≤(Real.sqrt d)^d*(max s₀ (u+2))^6) {j : ℕ} (hj : 1 ≤ j)
    (h₁ : poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) :
    transitionLaw (poissonGreedyLaw μ cfg) j w F ≤
      ENNReal.ofReal (((j:ℝ)^10)⁻¹+(Real.sqrt d)^d*(4*s₀)^6*2^(d-1)/(j:ℝ)^(((d:ℝ)-7)/4)) := by
  let b := (j:ℝ)^(1/4:ℝ)
  have b1 : 1 ≤ b := Real.one_le_rpow (by exact_mod_cast hj) (by norm_num)
  have ret : transitionLaw (poissonGreedyLaw μ cfg) j w (ball w b) ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹) := by
    have m : MeasurableSet ((fun z : Space d => w+z) ⁻¹' ball w b) :=
      measurableSet_ball.preimage (measurable_const.add measurable_id)
    rw [hp.poissonGreedyLaw_eq_translatedFreshLaw,translated_transition_apply _ _ _ measurableSet_ball,
      Measure.map_apply (measurable_pi_apply j) m]
    apply (measure_mono ?_).trans h₁
    intro Y h
    have near : dist (w+Y j) w < b := h
    change ‖Y j‖ ≤ b
    simpa only [dist_eq_norm,add_sub_cancel_left] using near.le
  have pow : b^(d-7) = (j:ℝ)^(((d:ℝ)-7)/4) := by
    dsimp only [b]
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg (α:=ℝ) j),Nat.cast_sub hd]
    congr 1
    push_cast
    ring
  have far := localized_far_endpoint hd hp w F mF hj (by positivity : 0≤(Real.sqrt d)^d) hs b1 cover
  have contains : F⊆ball w b ∪ (F \ ball w b) := by
    intro z hz
    by_cases near : z∈ball w b
    · exact Or.inl near
    · exact Or.inr ⟨hz,near⟩
  have h := (measure_mono (μ:=transitionLaw (poissonGreedyLaw μ cfg) j w) contains).trans
    ((measure_union_le ..).trans (add_le_add (le_refl _) far))
  rw [pow] at h
  exact h.trans ((add_le_add ret le_rfl).trans_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm)

theorem relaxed_late_hit_of_h1 (hd : 7 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (W : Path d) (n : ℕ) (w : Space d)
    {s₀ : ℝ} (hs : 1 ≤ s₀) (relaxed : ∀ s, s₀ ≤ s →
      protectedMass univ (freeQuery W) n (ball w s) ≤ ENNReal.ofReal (s^6)) {j : ℕ} (hj : 1 ≤ j)
    (h₁ : poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) :
    transitionLaw (poissonGreedyLaw μ cfg) j w (protectedHistory univ (freeQuery W) n) ≤
      ENNReal.ofReal (((j:ℝ)^10)⁻¹+(Real.sqrt d)^d*(4*s₀)^6*2^(d-1)/(j:ℝ)^(((d:ℝ)-7)/4)) := by
  have mF : MeasurableSet (protectedHistory univ (freeQuery W) n) := by
    rw [← completedSweep_eq_protectedHistory]; exact (isClosed_completedSweep ..).measurableSet
  exact covered_late_hit_of_h1 hd hp _ mF w hs
    (fun u _ => relaxed_history_unit_cover (by omega) W n w relaxed u) hj h₁

end Capacity.Paper62
