import Capacity.DemonInitialCoupling
import Capacity.GreedyBallOverlap
import Capacity.AnnularSeed

/-! A direct first-large-jump bound. Before the first crossing of a radius,
all old search balls have smaller radii; greedy minimality then leaves at
least half of the new search ball unexplored. No comparison error is paid. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity

theorem greedy_fresh_volume_half_before_large_jump
    {d : ℕ} (hd : 0 < d) {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hcap : ∀ i < n, dist (greedyPath S start i) (greedyPath S start (i + 1)) ≤ ρ)
    (hsmall : (n : ℝ) * (Real.sqrt 3 / 2) ^ d ≤ 1 / 2) :
    (volume (ball (0 : Space d) ρ)).toReal / 2 ≤
      freshJumpVolume n ρ (greedyPath S start) := by
  apply freshJumpVolume_half_of_local_volume
  rw [pathHistory_greedyPath]
  apply (greedy_closed_history_overlap hd hlocal hinfinite start n hρ hcap).trans
  have he := ENNReal.ofReal_le_ofReal hsmall
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity)] at he
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hhalf] at he
  have hh := mul_le_mul' he (le_refl (volume (ball (0 : Space d) ρ)))
  simpa only [mul_assoc, div_eq_mul_inv, one_mul,
    mul_comm (2⁻¹ : ℝ≥0∞)] using hh

theorem UnitPoissonCountLaw.first_large_jump_tail_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (start : Space d) (n : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hsmall : (n : ℝ) * (Real.sqrt 3 / 2) ^ d ≤ 1 / 2) :
    poissonGreedyLaw μ config start (finiteJumpEvent n ρ) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal
        (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) := by
  let a := (volume (ball (0 : Space d) ρ)).toReal / 2
  let A := fun i : ℕ => {v : Path d | a ≤ freshJumpVolume i ρ v ∧
    ρ ≤ dist (v i) (v (i + 1))}
  have hA (i : ℕ) : MeasurableSet (A i) :=
    (measurableSet_le measurable_const (measurable_freshJumpVolume i ρ)).inter
      (measurableSet_le measurable_const ((measurable_pi_apply i).dist
        (measurable_pi_apply (i + 1))))
  have hU : MeasurableSet (⋃ i ∈ Finset.range n, A i) :=
    MeasurableSet.biUnion (Set.to_countable _) (fun i _ => hA i)
  have hsub : ∀ᵐ ω ∂μ, greedyPath (config ω).1 start ∈ finiteJumpEvent n ρ →
      greedyPath (config ω).1 start ∈ ⋃ i ∈ Finset.range n, A i := by
    filter_upwards [hProcess.ae_infinite hd] with ω hi hlong
    let W := greedyPath (config ω).1 start
    have hex : ∃ i, ρ ≤ dist (W i) (W (i + 1)) := by
      obtain ⟨i, _, h⟩ := hlong
      exact ⟨i, h⟩
    let j := Nat.find hex
    have hj : j < n := by
      obtain ⟨i, hin, h⟩ := hlong
      exact (Nat.find_min' hex h).trans_lt hin
    have hcap : ∀ i < j, dist (W i) (W (i + 1)) ≤ ρ := by
      intro i hij
      exact (lt_of_not_ge (Nat.find_min hex hij)).le
    have hs : (j : ℝ) * (Real.sqrt 3 / 2) ^ d ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (by positivity)).trans hsmall
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj,
      greedy_fresh_volume_half_before_large_jump hd (config ω).2 hi start j hρ hcap hs,
      Nat.find_spec hex⟩
  have hbound : poissonGreedyLaw μ config start (finiteJumpEvent n ρ) ≤
      poissonGreedyLaw μ config start (⋃ i ∈ Finset.range n, A i) := by
    rw [poissonGreedyLaw,
      Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable start)
        (measurableSet_finiteJumpEvent n ρ),
      Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable start) hU]
    exact measure_mono_ae hsub
  calc
    _ ≤ _ := hbound
    _ ≤ ∑ i ∈ Finset.range n, poissonGreedyLaw μ config start (A i) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-a)) := by
      exact Finset.sum_le_sum (fun i _ =>
        hProcess.fresh_volume_jump_tail_le hc hd start i ρ a)
    _ = _ := by simp [a, neg_div, nsmul_eq_mul]

theorem UnitPoissonCountLaw.first_large_jump_tail
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsmall : (n : ℝ) * (Real.sqrt 3 / 2) ^ d ≤ 1 / 2) :
    poissonGreedyLaw μ config start (finiteJumpEvent n ρ) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal
        (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) := by
  have h := hProcess.completion.first_large_jump_tail_of_measurable
    hProcess.configuration_measurable_completion hd start n hρ hsmall
  rwa [hProcess.poissonGreedyLaw_completion] at h

theorem UnitPoissonCountLaw.distant_endpoint_le_first_large_jump
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (start v : Space d) {n : ℕ} (hn : 0 < n)
    (hfar : 2 * Real.sqrt d ≤ dist v start) :
    poissonGreedyLaw μ config start ((fun w => w n) ⁻¹' ball v (Real.sqrt d)) ≤
      poissonGreedyLaw μ config start (finiteJumpEvent n (dist v start / (2 * n))) := by
  rw [poissonGreedyLaw,
    Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable start)
      (isOpen_ball.measurableSet.preimage (measurable_pi_apply n)),
    Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable start)
      (measurableSet_finiteJumpEvent _ _)]
  apply measure_mono
  intro ω hω
  by_contra h
  let W := greedyPath (config ω).1 start
  have hcap : W ∈ cappedPath n (dist v start / (2 * n)) := by
    intro i hi
    exact (lt_of_not_ge (fun hlarge => h ⟨i, hi, hlarge⟩)).le
  have hx := cappedPath_displacement (show W 0 = start from rfl) hcap n le_rfl
  have ht := dist_triangle v (W n) start
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ) * (dist v start / (2 * n)) = dist v start / 2 := by field_simp
  rw [he, ← dist_eq_norm] at hx
  have hm : dist v (W n) < Real.sqrt d := by simpa only [mem_preimage, mem_ball, dist_comm] using hω
  linarith

end Capacity
