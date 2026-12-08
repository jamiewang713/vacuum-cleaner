import Capacity.BrownianGeometricEnvelope

/-! The geometric envelope in the boundary-layer variables of Lemma 5.
The loss exponent can be any fixed positive number, uniformly in dimension
and in the Brownian variance parameter. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

/-- The scale inequalities turn the geometric covering ratio into h/delta. -/
theorem transverse_cover_ratio_bound {M m σ δ h L H T : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hσ : 0 < σ) (hδ : 0 < δ)
    (hh : 0 < h) (hL : 0 < L) (hH : 0 < H)
    (hδh : δ ≤ h) (hmh : m * h ≤ L) (hT : T ≤ H * h ^ 2 / σ ^ 2) :
    1 + 3 * T / (δ * L / (8 * M * m * σ ^ 2)) ≤
      (1 + 24 * M * H) * (h / δ) := by
  have htime : σ ^ 2 * T ≤ H * h ^ 2 := by
    have ht := (le_div_iff₀ (sq_pos_of_pos hσ)).mp hT
    nlinarith
  have hprod : m * (σ ^ 2 * T) ≤ H * h * L := by
    calc
      _ ≤ m * (H * h ^ 2) := mul_le_mul_of_nonneg_left htime hm.le
      _ = H * h * (m * h) := by ring
      _ ≤ H * h * L := mul_le_mul_of_nonneg_left hmh (mul_pos hH hh).le
  have hratio : 3 * T / (δ * L / (8 * M * m * σ ^ 2)) ≤ 24 * M * H * (h / δ) := by
    calc
      _ = (24 * M / (δ * L)) * (m * (σ ^ 2 * T)) := by field_simp; ring
      _ ≤ (24 * M / (δ * L)) * (H * h * L) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by field_simp
  have hunit : 1 ≤ h / δ := (le_div_iff₀ hδ).mpr (by simpa using hδh)
  calc
    _ ≤ 1 + 24 * M * H * (h / δ) := add_le_add le_rfl hratio
    _ ≤ h / δ + 24 * M * H * (h / δ) := add_le_add hunit le_rfl
    _ = _ := by ring

universe u v

/-- The transverse Brownian estimate with any prescribed power loss.
The constants precede the dimension, probability space, process, and all
scales. Only ordinary Brownian data and the displayed scale range are inputs.
In particular the probability conclusion is not an added model hypothesis. -/
theorem brownian_transverse_estimate {η H : ℝ} (hη : 0 < η) (hH : 0 < H) :
    ∃ M c : ℝ, 1 ≤ M ∧ 0 < c ∧
      ∀ {ι : Type u} {Ω : Type v} [Fintype ι] [Nonempty ι] [DecidableEq ι]
        [MeasurableSpace Ω] {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ},
      IsBrownianFamily B P → (∀ i s, Measurable (B i s)) →
      ∀ {σ δ h L : ℝ}, 0 < σ → 0 < δ → 0 < h → 0 < L → δ ≤ h →
        (Fintype.card ι : ℝ) * h ≤ L → ∀ {T : ℝ≥0}, (T : ℝ) ≤ H * h ^ 2 / σ ^ 2 →
      c * (δ / h) ^ η ≤ P.real (brownianLinearEnvelope (fun i s ω ↦ σ * B i s ω)
        (δ * L / 8) (16 * M * Fintype.card ι * σ ^ 2) T) := by
  obtain ⟨M, hM, hq⟩ := geometric_probability_parameter hη
  let c := (4 : ℝ) ^ (-η) * (1 + 24 * M * H) ^ (-η)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨M, c, hM, hc, ?_⟩
  intro ι Ω _ _ _ _ P B hB hBm σ δ h L hσ hδ hh hL hδh hmh T hT
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let a : ℝ≥0 := ⟨δ * L / (8 * M * Fintype.card ι * σ ^ 2), by positivity⟩
  have ha : 0 < a := by
    change (0 : ℝ) < δ * L / (8 * M * Fintype.card ι * σ ^ 2)
    positivity
  have hbase := brownian_geometric_envelope_lower hB hBm ha T hM hη.le hq
  have hratio : 1 + 3 * (T : ℝ) / a ≤ (1 + 24 * M * H) * (h / δ) :=
    transverse_cover_ratio_bound hMpos hm hσ hδ hh hL hH hδh hmh hT
  have hratioPos : 0 < 1 + 3 * (T : ℝ) / a := by positivity
  have hp := Real.rpow_le_rpow_of_nonpos hratioPos hratio (neg_nonpos.mpr hη.le)
  have hprob : c * (δ / h) ^ η ≤
      (4 : ℝ) ^ (-η) * (1 + 3 * (T : ℝ) / a) ^ (-η) := by
    have heq : ((1 + 24 * M * H) * (h / δ)) ^ (-η) =
        (1 + 24 * M * H) ^ (-η) * (δ / h) ^ η := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_neg_eq_inv_rpow (h / δ) η, inv_div]
    rw [heq] at hp
    calc
      _ = (4 : ℝ) ^ (-η) * ((1 + 24 * M * H) ^ (-η) * (δ / h) ^ η) := by dsimp [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.rpow_pos_of_pos (by norm_num) _).le
  have hintercept : σ ^ 2 * (M * Fintype.card ι * (a : ℝ)) = δ * L / 8 := by
    change σ ^ 2 * (M * Fintype.card ι *
      (δ * L / (8 * M * Fintype.card ι * σ ^ 2))) = δ * L / 8
    field_simp
  have hsub : brownianLinearEnvelope B (M * Fintype.card ι * a) (16 * M * Fintype.card ι) T ⊆
      brownianLinearEnvelope (fun i s ω ↦ σ * B i s ω)
        (δ * L / 8) (16 * M * Fintype.card ι * σ ^ 2) T := by
    intro ω hω s hs
    have hh := mul_le_mul_of_nonneg_left (hω s hs) (sq_nonneg σ)
    rw [mul_add, hintercept] at hh
    have he : (∑ i, (σ * B i s ω) ^ 2) = σ ^ 2 * ∑ i, (B i s ω) ^ 2 := by
      simp [mul_pow, Finset.mul_sum]
    change (∑ i, (σ * B i s ω) ^ 2) ≤ _
    rw [he]
    nlinarith [hh]
  exact hprob.trans (hbase.trans (measureReal_mono hsub))

end Capacity
