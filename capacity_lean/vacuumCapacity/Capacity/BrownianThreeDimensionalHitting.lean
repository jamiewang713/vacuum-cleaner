import Capacity.BrownianDiscreteHitting

/-! A three-coordinate late-hit estimate, uniform in the final horizon.
First hits are charged to the endpoints of blocks of order the squared
target radius; the three-dimensional endpoint series is summable. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : Fin 3 → ℝ≥0 → Ω → ℝ}

theorem brownian_three_cube_endpoint_upper
    (hB : IsBrownianFamily B P) {t : ℝ≥0} (ht : 0 < t)
    (z : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | (fun i ↦ B i t ω) ∈ coordinateCube z r} ≤
      8 * r ^ 3 * (t : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hlo := brownian_cube_endpoint_upper hB ht z hr
  have he : (2 * r / Real.sqrt (t : ℝ)) ^ 3 =
      8 * r ^ 3 * (t : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hs : (Real.sqrt (t : ℝ)) ^ 3 = (t : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul t.coe_nonneg]
      norm_num
    rw [div_pow, mul_pow, hs, Real.rpow_neg t.coe_nonneg]
    norm_num
    ring
  exact hlo.trans_eq he

theorem brownian_three_cube_hit_tail_bound
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (z : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) {K J : ℕ}
    (hK : 0 < K) (hJ : 0 < J) (hbudget : 6 * (K : ℝ) ≤ r ^ 2) (H : ℕ) :
    P.real {ω | ∃ n : ℕ, J * K ≤ n ∧ n ≤ H ∧
      (fun i ↦ B i n ω) ∈ coordinateCube z r} ≤
      256 * r ^ 3 * (K : ℝ) ^ (-(3 / 2 : ℝ)) * (J : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let E := fun j : ℕ ↦ {ω | ∃ n : ℕ, (j + J) * K ≤ n ∧ n ≤ (j + J + 1) * K ∧
    (fun i ↦ B i n ω) ∈ coordinateCube z r}
  let C : ℝ := 128 * r ^ 3 * (K : ℝ) ^ (-(3 / 2 : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE j : P.real (E j) ≤ C * ((j + J + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hblock := brownian_cube_hit_block_bound hB hBm z hr ((j + J) * K) ((j + J + 1) * K)
      (by push_cast; nlinarith : 2 * (3 : ℝ) * (((j + J + 1) * K : ℕ) - (((j + J) * K : ℕ) : ℝ)) ≤ r ^ 2)
    have hb : (0 : ℝ≥0) < (((j + J + 1) * K : ℕ) : ℝ≥0) := by positivity
    have hend := brownian_three_cube_endpoint_upper hB hb z (show 0 ≤ 2 * r by positivity)
    calc
      _ ≤ 2 * P.real {ω | (fun i ↦ B i (((j + J + 1) * K : ℕ) : ℝ≥0) ω) ∈ coordinateCube z (2 * r)} := hblock
      _ ≤ 2 * (8 * (2 * r) ^ 3 * (((j + J + 1) * K : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hend (by norm_num)
      _ = _ := by
        simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg (j + J + 1)) (Nat.cast_nonneg K)]
        dsimp [C]
        ring
  have hsub : {ω | ∃ n : ℕ, J * K ≤ n ∧ n ≤ H ∧
      (fun i ↦ B i n ω) ∈ coordinateCube z r} ⊆ ⋃ j ∈ Finset.range (H + 1), E j := by
    rintro ω ⟨n, hJn, hnH, hn⟩
    have hJq : J ≤ n / K := (Nat.le_div_iff_mul_le hK).mpr hJn
    have hq : n / K ≤ n := Nat.div_le_self n K
    refine mem_iUnion.mpr ⟨n / K - J, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    refine ⟨n, ?_, ?_, hn⟩
    · rw [Nat.sub_add_cancel hJq]
      exact Nat.div_mul_le_self n K
    · rw [Nat.sub_add_cancel hJq]
      have he := Nat.mod_add_div n K
      have hm := Nat.mod_lt n hK
      nlinarith
  have hseries := rpow_tail_sum_le (α := (3 / 2 : ℝ)) (by norm_num) hJ (H + 1)
  norm_num only [show 1 - (3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hseries
  calc
    _ ≤ P.real (⋃ j ∈ Finset.range (H + 1), E j) :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    _ ≤ ∑ j ∈ Finset.range (H + 1), P.real (E j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (H + 1), C * ((j + J + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Finset.sum_le_sum fun j _ ↦ hE j
    _ = C * ∑ j ∈ Finset.range (H + 1), ((j + J + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ C * ((J : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2)) := mul_le_mul_of_nonneg_left hseries hC
    _ = _ := by dsimp [C]; ring

/-- A remote target is unlikely to be hit at any integer time up to H.
The early part uses a one-coordinate maximal bound, and the late part
uses the summable three-coordinate estimate. The right side is independent of H. -/
theorem brownian_three_cube_remote_hit_bound
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (z : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) {K J : ℕ}
    (hK : 0 < K) (hJ : 0 < J) (hbudget : 6 * (K : ℝ) ≤ r ^ 2)
    (i : Fin 3) (hfar : r < |z i|) (H : ℕ) :
    P.real {ω | ∃ n : ℕ, n ≤ H ∧ (fun j ↦ B j n ω) ∈ coordinateCube z r} ≤
      (J : ℝ) * K / (|z i| - r) ^ 2 +
      256 * r ^ 3 * (K : ℝ) ^ (-(3 / 2 : ℝ)) * (J : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let E := brownianMaxEvent (B i) ((J * K : ℕ) : ℝ≥0) (|z i| - r)
  let F := {ω | ∃ n : ℕ, J * K ≤ n ∧ n ≤ H ∧ (fun j ↦ B j n ω) ∈ coordinateCube z r}
  have hsub : {ω | ∃ n : ℕ, n ≤ H ∧ (fun j ↦ B j n ω) ∈ coordinateCube z r} ⊆ E ∪ F := by
    rintro ω ⟨n, hnH, hn⟩
    by_cases htime : J * K ≤ n
    · exact Or.inr ⟨n, htime, hnH, hn⟩
    · refine Or.inl ⟨(n : ℝ≥0), ⟨zero_le, by exact_mod_cast (le_of_not_ge htime)⟩, ?_⟩
      have hc := hn i
      have ht := abs_add_le (z i - B i n ω) (B i n ω)
      rw [sub_add_cancel] at ht
      rw [abs_sub_comm] at ht
      linarith
  have hE : P.real E ≤ (J : ℝ) * K / (|z i| - r) ^ 2 := by
    simpa only [E, Nat.cast_mul, NNReal.coe_mul, NNReal.coe_natCast] using
      brownian_maximal_bound_ae (hB.coordinate i) (hBm i)
        ((J * K : ℕ) : ℝ≥0) (show 0 < |z i| - r by linarith)
  have hF := brownian_three_cube_hit_tail_bound hB hBm z hr hK hJ hbudget H
  exact (measureReal_mono hsub).trans ((measureReal_union_le E F).trans (add_le_add hE hF))

end Capacity
