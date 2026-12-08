import Capacity.ThickeningKernel
import Capacity.KernelSeries
import Capacity.SmallDimensionVolume

/-! Quantitative late avoidance with the actual neighborhood-enlargement cost.

The pointwise and finite-time estimates below follow from H1 and thickened volume.
The relevant decay exponent loses 1/25 when the forbidden radius is n^(4 xi).
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace Capacity

def thickeningKernelConstant (d : ℕ) : ℝ := (3 + 4 * Real.sqrt d) ^ d

def avoidanceExponent (d : ℕ) : ℝ := (d : ℝ) / 2 - 1 / (100 * (d : ℝ)) - 1 / 25

theorem avoidanceExponent_gt_one {d : ℕ} (hd : 3 < d) : 1 < avoidanceExponent d := by
  have h := alpha_ge_four_thirds (d := (d : ℝ)) (by exact_mod_cast hd)
  unfold avoidanceExponent
  linarith

theorem thickening_cover_count_le {d : ℕ} {s : ℝ} (hs : 1 ≤ s) :
    (((⌊2 * (s + 2 * Real.sqrt d)⌋₊ + 1) ^ d : ℕ) : ℝ) ≤
      thickeningKernelConstant d * s ^ d := by
  have hs0 : 0 ≤ s := by linarith
  have hδ := Real.sqrt_nonneg (d : ℝ)
  have hfloor := Nat.floor_le (show 0 ≤ 2 * (s + 2 * Real.sqrt d) by positivity)
  have hbase : ((⌊2 * (s + 2 * Real.sqrt d)⌋₊ : ℝ) + 1) ≤
      (3 + 4 * Real.sqrt d) * s := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hs)]
  have hpow := pow_le_pow_left₀ (by positivity) hbase d
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, mul_pow, thickeningKernelConstant]
    using hpow

theorem clearance_power_mul_timeDecay {d t : ℕ} (hd : 0 < d) (ht : 1 ≤ t) :
    (((t : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) ^ d) * timeDecay d t =
      (t : ℝ) ^ (-avoidanceExponent d) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
  unfold timeDecay
  rw [← Real.rpow_add htpos]
  congr 1
  unfold avoidanceExponent
  field_simp
  ring

theorem H1.transition_clearance_neighborhood_le {d : ℕ} (hd : 0 < d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < T) (u : Space d)
    [IsProbabilityMeasure (law u)] (A : Set (Space d)) :
    transitionLaw law t u (cthickening ((t : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) A) ≤
      ENNReal.ofReal (thickeningKernelConstant d) * ENNReal.ofReal C *
        volume (cthickening (Real.sqrt d) A) *
          ENNReal.ofReal ((t : ℝ) ^ (-avoidanceExponent d)) := by
  let s := (t : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))
  have hs : 1 ≤ s := Real.one_le_rpow (by exact_mod_cast ht) (by positivity)
  have hcount := ENNReal.ofReal_le_ofReal (thickening_cover_count_le (d := d) hs)
  rw [ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (show 0 ≤ thickeningKernelConstant d by unfold thickeningKernelConstant; positivity)]
    at hcount
  have hprod : ENNReal.ofReal (s ^ d) * ENNReal.ofReal (timeDecay d t) =
      ENNReal.ofReal ((t : ℝ) ^ (-avoidanceExponent d)) := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ s ^ d by positivity)]
    exact congrArg ENNReal.ofReal (clearance_power_mul_timeDecay hd ht)
  calc
    _ ≤ (((⌊2 * (s + 2 * Real.sqrt d)⌋₊ + 1) ^ d : ℕ) *
        (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t))) *
          volume (cthickening (Real.sqrt d) A) :=
      hH1.transition_cthickening_le hd ht htT u A (by positivity)
    _ ≤ (ENNReal.ofReal (thickeningKernelConstant d) * ENNReal.ofReal (s ^ d) *
        (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t))) *
          volume (cthickening (Real.sqrt d) A) := by gcongr
    _ = ENNReal.ofReal (thickeningKernelConstant d) * ENNReal.ofReal C *
        volume (cthickening (Real.sqrt d) A) *
          (ENNReal.ofReal (s ^ d) * ENNReal.ofReal (timeDecay d t)) := by ring
    _ = _ := by rw [hprod]

/-- The event uses times N+1 through N+M, all strictly below the H1 horizon. -/
theorem H1.late_clearance_failure_le {d : ℕ} (hd : 3 < d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    (u : Space d) [IsProbabilityMeasure (law u)] (A : Set (Space d))
    {N M : ℕ} (hN : 0 < N) (hT : ((N + M : ℕ) : ℝ) < T) :
    law u {v | ∃ i ∈ Finset.range M,
      v (i + N + 1) ∈ cthickening
        (((i + N + 1 : ℕ) : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) A} ≤
      ENNReal.ofReal (thickeningKernelConstant d) * ENNReal.ofReal C *
        volume (cthickening (Real.sqrt d) A) *
          ENNReal.ofReal ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1)) := by
  classical
  let E (i : ℕ) : Set (Space d) := cthickening
    (((i + N + 1 : ℕ) : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) A
  let K := ENNReal.ofReal (thickeningKernelConstant d) * ENNReal.ofReal C *
    volume (cthickening (Real.sqrt d) A)
  have hevent : {v : Path d | ∃ i ∈ Finset.range M, v (i + N + 1) ∈ E i} =
      ⋃ i ∈ Finset.range M, (fun v : Path d => v (i + N + 1)) ⁻¹' E i := by
    ext v
    simp
  change law u {v | ∃ i ∈ Finset.range M, v (i + N + 1) ∈ E i} ≤ _
  rw [hevent]
  calc
    _ ≤ ∑ i ∈ Finset.range M, law u ((fun v : Path d => v (i + N + 1)) ⁻¹' E i) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range M, K *
        ENNReal.ofReal (((i + N + 1 : ℕ) : ℝ) ^ (-avoidanceExponent d)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiM := Finset.mem_range.mp hi
      have htime : ((i + N + 1 : ℕ) : ℝ) < T :=
        lt_of_le_of_lt (by exact_mod_cast (show i + N + 1 ≤ N + M by omega)) hT
      rw [← transitionLaw_apply _ _ _ isClosed_cthickening.measurableSet]
      exact hH1.transition_clearance_neighborhood_le (by omega) (by omega) htime u A
    _ = K * ENNReal.ofReal
        (∑ i ∈ Finset.range M, ((i + N + 1 : ℕ) : ℝ) ^ (-avoidanceExponent d)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (rpow_tail_sum_le (avoidanceExponent_gt_one hd) hN M)) K

namespace Parameters

theorem thickened_volume_le_of_local_nonheavy {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {A : Set (Space d)} (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) :
    volume (cthickening (Real.sqrt d) A) ≤
      ENNReal.ofReal ((8 * p.r) ^ ((d : ℝ) / 2)) := by
  have hr : 0 < p.r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (p.admissible_scale_bounds hp).1
  have hδ : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by have := hp.1; omega : 0 < d))
  have hδr : Real.sqrt d < p.r := by
    have h := p.inductionMinRadius_le_localRadius hp
    unfold inductionMinRadius at h
    linarith
  have hsub : cthickening (Real.sqrt d) A ⊆ ball p.x (4 * p.r) := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' hr hδr A hz)
    have hax : dist a p.x < 3 * p.r := hA ha
    have := dist_triangle z a p.x
    change dist z p.x < 4 * p.r
    linarith
  have hmass : volume (cthickening (Real.sqrt d) A) ≤ inductionHeavyThreshold d (4 * p.r) := by
    have h := (lt_of_not_ge hn).le
    simpa only [inter_eq_left.mpr hsub] using h
  have hball : (volume (ball p.x (4 * p.r))).toReal ≤ (8 * p.r) ^ d := by
    have h := ({p with r := 4 * p.r}).localVolume_le_cube (by positivity) univ
    simpa only [localVolume, univ_inter, localBall, show 2 * (4 * p.r) = 8 * p.r by ring] using h
  apply hmass.trans
  unfold inductionHeavyThreshold
  rw [← volume_ball_center_eq p.x (4 * p.r)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.sqrt ((8 * p.r) ^ d) := Real.sqrt_le_sqrt hball
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : 0 ≤ 8 * p.r)]
      congr 1
      ring

theorem late_nonheavy_clearance_failure_le {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] {A : Set (Space d)}
    (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {N M : ℕ} (hN : 0 < N) (hT : ((N + M : ℕ) : ℝ) < p.T) :
    law u {v | ∃ i ∈ Finset.range M,
      v (i + N + 1) ∈ cthickening (((i + N + 1 : ℕ) : ℝ) ^ (4 * p.xi)) A} ≤
      ENNReal.ofReal (thickeningKernelConstant d) * ENNReal.ofReal C *
        ENNReal.ofReal ((8 * p.r) ^ ((d : ℝ) / 2)) *
          ENNReal.ofReal ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1)) := by
  have h := hH1.late_clearance_failure_le hp.1 u A hN hT
  have hmass := p.thickened_volume_le_of_local_nonheavy hp hA hn
  exact h.trans (by gcongr)

end Parameters
end Capacity
