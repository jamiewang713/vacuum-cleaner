import Capacity.PoissonDirectionalMoments
import Mathlib.MeasureTheory.Group.Measure

/-! A thin strip in a ball is bounded by packing centered translates into
a slightly larger ball. This avoids any extra slicing or spherical-law
premise in the first-jump estimate. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace Capacity

def ballStrip {d : ℕ} (e : Space d) (ρ δ : ℝ) : Set (Space d) :=
  {y | ‖y‖ < ρ ∧ 0 ≤ ⟪e, y⟫ ∧ ⟪e, y⟫ < δ}

theorem measurableSet_ballStrip {d : ℕ} (e : Space d) (ρ δ : ℝ) :
    MeasurableSet (ballStrip e ρ δ) := by
  exact (measurableSet_lt (measurable_norm : Measurable (fun y : Space d => ‖y‖)) measurable_const).inter
    ((measurableSet_le measurable_const (show Measurable (fun y : Space d => ⟪e, y⟫) by fun_prop)).inter
      (measurableSet_lt (show Measurable (fun y : Space d => ⟪e, y⟫) by fun_prop) measurable_const))

theorem ballStrip_packing {d : ℕ} {e : Space d} (he : ‖e‖ = 1)
    (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (N : ℝ≥0∞) * volume (ballStrip e ρ δ) ≤
      volume (ball (0 : Space d) (ρ + (N : ℝ) / 2 * δ)) := by
  classical
  let c (i : Fin N) : ℝ := ((i : ℕ) - (N : ℝ) / 2) * δ
  let S (i : Fin N) : Set (Space d) := (fun y => -(c i • e) + y) ⁻¹' ballStrip e ρ δ
  have hS (i : Fin N) : MeasurableSet (S i) :=
    (measurableSet_ballStrip e ρ δ).preimage (by fun_prop)
  have hv (i : Fin N) : volume (S i) = volume (ballStrip e ρ δ) :=
    measure_preimage_add volume (-(c i • e)) _
  have he2 : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hcoord (i : Fin N) {y : Space d} (hy : y ∈ S i) :
      c i ≤ ⟪e, y⟫ ∧ ⟪e, y⟫ < c i + δ := by
    have hl := hy.2.1
    have hu := hy.2.2
    simp only [inner_add_right, inner_neg_right, real_inner_smul_right, he2, mul_one] at hl hu
    constructor <;> linarith
  have hdj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    have hi := hcoord i hyi
    have hj := hcoord j hyj
    have hijval : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hijval with hijlt | hjilt
    · have ht : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hijlt)
      have hsep : c i + δ ≤ c j := by dsimp [c]; nlinarith
      linarith
    · have ht : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hjilt)
      have hsep : c j + δ ≤ c i := by dsimp [c]; nlinarith
      linarith
  have hsub : (⋃ i, S i) ⊆ ball (0 : Space d) (ρ + (N : ℝ) / 2 * δ) := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hiN : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    have hc : |c i| ≤ (N : ℝ) / 2 * δ := by
      apply abs_le.mpr
      dsimp [c]
      constructor <;> nlinarith
    have hnorm : ‖c i • e‖ ≤ (N : ℝ) / 2 * δ := by simpa [norm_smul, he] using hc
    have ht := norm_add_le (-(c i • e) + y) (c i • e)
    have hid : -(c i • e) + y + c i • e = y := by abel
    rw [hid] at ht
    simpa only [mem_ball, dist_zero_right] using
      lt_of_le_of_lt ht (add_lt_add_of_lt_of_le hi.1 hnorm)
  calc
    _ = volume (⋃ i, S i) := by rw [measure_iUnion hdj hS, tsum_fintype]; simp [hv]
    _ ≤ _ := measure_mono hsub

/-- With the manuscript's delta=rho/(16*d^2), 32*d centered translates
give the sufficient bound 3/32. The final first-jump lower bound remains 1/8. -/
theorem ballStrip_volume_le {d : ℕ} (hd : 0 < d) {e : Space d} (he : ‖e‖ = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d) :
    volume (ballStrip e ρ (ρ / (16 * (d : ℝ) ^ 2))) ≤ ENNReal.ofReal (3 / 32 : ℝ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ : 0 < ρ / (16 * (d : ℝ) ^ 2) := by positivity
  have hp := ballStrip_packing he ρ hδ (32 * d)
  have hr : ρ + ((32 * d : ℕ) : ℝ) / 2 * (ρ / (16 * (d : ℝ) ^ 2)) =
      (1 + (d : ℝ)⁻¹) * ρ := by push_cast; field_simp; ring
  rw [hr, Measure.addHaar_ball_mul_of_pos volume _ (by positivity),
    finrank_euclideanSpace, Fintype.card_fin, hv] at hp
  have hexp : (1 + (d : ℝ)⁻¹) ^ d ≤ 3 :=
    Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le
  have hp' := hp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) le_rfl)
  have hfinite : volume (ballStrip e ρ (ρ / (16 * (d : ℝ) ^ 2))) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (t := ball (0 : Space d) ρ) ?_) measure_ball_lt_top
    intro y hy
    simpa only [mem_ball, dist_zero_right] using hy.1
  have hreal := ENNReal.toReal_mono (by finiteness) hp'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
    Nat.cast_mul, Nat.cast_ofNat] at hreal
  norm_num at hreal
  have hs : (volume (ballStrip e ρ (ρ / (16 * (d : ℝ) ^ 2)))).toReal ≤ (3 / 32 : ℝ) := by
    nlinarith
  rw [← ENNReal.ofReal_toReal hfinite]
  exact ENNReal.ofReal_le_ofReal hs

end Capacity
