import Capacity.PoissonOccupancyGrid

/-! Occupancy bounds after erasing a fixed bounded old history. The number
of newly consumed points, rather than the age of the erased history, controls
the lower Poisson tail. This prepares short-window bounds after good times. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

theorem fresh_window_volume_lower {d : ℕ} {A : Set (Space d)}
    (hA : MeasurableSet A) (F : PoissonWindow d) (u : Space d) (R a : ℝ)
    (hsub : F.1 ⊆ ball u R)
    (hmass : ENNReal.ofReal a + volume (A ∩ ball u R) ≤ volume F.1) :
    a ≤ (volume (F.1 \ A)).toReal := by
  have hfinite : volume (F.1 ∩ A) ≠ ∞ :=
    ne_top_of_le_ne_top (poissonWindow_volume_ne_top F) (measure_mono inter_subset_left)
  have hbalance := measure_inter_add_sdiff F.1 hA (μ := volume)
  have hinc : F.1 ∩ A ⊆ A ∩ ball u R := fun _ hz => ⟨hz.2, hsub hz.1⟩
  have hbound : volume (F.1 ∩ A) + ENNReal.ofReal a ≤
      volume (F.1 ∩ A) + volume (F.1 \ A) := by
    rw [hbalance, add_comm]
    exact (add_le_add le_rfl (measure_mono hinc)).trans hmass
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top (poissonWindow_volume_ne_top F) (measure_mono sdiff_subset))).mp
      (ENNReal.le_of_add_le_add_left hfinite hbound)

theorem UnitPoissonCountLaw.erased_finite_jump_le_cover
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {A : Set (Space d)} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (u : Space d) (L : ℕ) {J a : ℝ} (hJ : 0 < J)
    {ι : Type*} (I : Finset ι) (F : ι → PoissonWindow d)
    (hcover : ∀ z ∈ closedBall u ((L : ℝ) * J), ∃ i ∈ I, (F i).1 ⊆ ball z J)
    (hvolume : ∀ i ∈ I, a ≤ (volume ((F i).1 \ A)).toReal) :
    μ {ω | greedyPath ((config ω).1 \ A) u ∈ finiteJumpEvent L J} ≤
      (I.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ L * Real.exp (-a / 2)) := by
  let E := fun i => windowIntersection Aᶜ hA.compl (F i)
  have hsub : {ω | greedyPath ((config ω).1 \ A) u ∈ finiteJumpEvent L J} ≤ᵐ[μ]
      (⋃ i ∈ I, {ω | configurationCount (E i) (config ω) ≤ L} : Set Ω) := by
    filter_upwards [hProcess.ae_infinite hd] with ω hi
    intro hw
    by_contra hbad
    let q := restrictConfiguration Aᶜ (config ω)
    have hq : q.1.Infinite := infinite_sdiff_of_locallyFinite (config ω).2 hi hAb
    have hcount : ∀ i ∈ I, L < configurationCount (F i) q := by
      intro i hiI
      rw [configurationCount_restrict Aᶜ hA.compl]
      exact lt_of_not_ge (fun h => hbad (mem_iUnion₂.mpr ⟨i, hiI, h⟩))
    have hj := greedy_steps_lt_of_cover_occupancy q hq u L hJ I F hcover hcount
    obtain ⟨k, hk, hlong⟩ := hw
    exact (not_lt_of_ge hlong) (hj k hk)
  apply (measure_mono_ae hsub).trans
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal ((2 : ℝ) ^ L * Real.exp (-a / 2)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (hProcess.window_count_lower_tail (E i) L).trans
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hv := hvolume i hi
      change a ≤ (volume ((F i).1 ∩ Aᶜ)).toReal at hv
      exact div_le_div_of_nonneg_right (neg_le_neg hv) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

def erasedOccupancyError (d L : ℕ) (a : ℝ) : ℝ≥0∞ :=
  ((4 * d * L + 3 : ℕ) : ℝ≥0∞) ^ d * ENNReal.ofReal ((2 : ℝ) ^ L * Real.exp (-a / 2))

/-- Every relevant covering window lies within (L+2)J of the restart point.
The old-history mass is paid once; only L new points can then be consumed. -/
theorem UnitPoissonCountLaw.erased_finite_jump_le_local_mass
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {A : Set (Space d)} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (u : Space d) (L : ℕ) {J a : ℝ} (hJ : 0 < J)
    (hmass : ENNReal.ofReal a + volume (A ∩ ball u (((L : ℝ) + 2) * J)) ≤
      volume (ball (0 : Space d) (J / 2))) :
    μ {ω | greedyPath ((config ω).1 \ A) u ∈ finiteJumpEvent L J} ≤ erasedOccupancyError d L a := by
  let I := (occupancyGridIndices d L).filter
    (fun k => dist (occupancyGridCenter u J k) u ≤ ((L : ℝ) + 1) * J)
  have hcover : ∀ z ∈ closedBall u ((L : ℝ) * J), ∃ k ∈ I,
      (occupancyGridWindow u J k).1 ⊆ ball z J := by
    intro z hz
    obtain ⟨k, hk, hdist⟩ := occupancyGrid_center_covers hd u L hJ z hz
    have hkI : k ∈ I := by
      apply Finset.mem_filter.mpr
      refine ⟨hk, ?_⟩
      have htri := dist_triangle (occupancyGridCenter u J k) z u
      rw [dist_comm (occupancyGridCenter u J k) z] at htri
      have hz' : dist z u ≤ (L : ℝ) * J := hz
      linarith
    refine ⟨k, hkI, ?_⟩
    intro y hy
    have hy' : dist y (occupancyGridCenter u J k) < J / 2 := hy
    have htri := dist_triangle y (occupancyGridCenter u J k) z
    rw [dist_comm (occupancyGridCenter u J k) z] at htri
    change dist y z < J
    linarith
  have hvolume : ∀ k ∈ I, a ≤ (volume ((occupancyGridWindow u J k).1 \ A)).toReal := by
    intro k hk
    apply fresh_window_volume_lower hA (occupancyGridWindow u J k) u (((L : ℝ) + 2) * J) a
    · intro y hy
      have hc := (Finset.mem_filter.mp hk).2
      have hy' : dist y (occupancyGridCenter u J k) < J / 2 := hy
      have htri := dist_triangle y (occupancyGridCenter u J k) u
      change dist y u < ((L : ℝ) + 2) * J
      linarith
    · simpa only [occupancyGridWindow, Measure.addHaar_ball_center volume] using hmass
  apply (hProcess.erased_finite_jump_le_cover hd hA hAb u L hJ I
    (occupancyGridWindow u J) hcover hvolume).trans
  have hcard : I.card ≤ (4 * d * L + 3) ^ d :=
    (Finset.card_filter_le _ _).trans_eq (occupancyGridIndices_card d L)
  exact mul_le_mul' (by exact_mod_cast hcard) le_rfl

end Capacity
