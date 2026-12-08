import Capacity.BrownianScaledStrip
import Capacity.BrownianTransverseEstimate
import Capacity.RadialBlockGeometry

/-! The scalar and transverse events imply a genuine Euclidean radial block.
The axis is a chosen coordinate; rotation to an arbitrary initial vector is
a separate application and is not silently assumed here. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- The vector path started at radius r on the chosen coordinate axis. -/
def brownianAxisPosition (B : ι → ℝ≥0 → Ω → ℝ) (i₀ : ι)
    (σ r : ℝ) (s : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ (if i = i₀ then r else 0) + σ * B i s ω)

theorem brownianAxisPosition_norm_sq (B : ι → ℝ≥0 → Ω → ℝ) (i₀ : ι)
    (σ r : ℝ) (s : ℝ≥0) (ω : Ω) :
    ‖brownianAxisPosition B i₀ σ r s ω‖ ^ 2 = (r + σ * B i₀ s ω) ^ 2 +
      ∑ j : {j : ι // j ≠ i₀}, (σ * B j s ω) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i, ((if i = i₀ then r else 0) + σ * B i s ω) ^ 2) = _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
  simp
  apply Finset.sum_congr rfl
  intro j _
  simp [j.property]

/-- Stay inside the protected outer ball and end at depth at least 2h. -/
def brownianAxisRadialEvent (B : ι → ℝ≥0 → Ω → ℝ) (i₀ : ι)
    (σ r L δ h : ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | (∀ s ∈ Icc 0 T, ‖brownianAxisPosition B i₀ σ r s ω‖ < L - δ / 4) ∧
    ‖brownianAxisPosition B i₀ σ r T ω‖ < L - 2 * h}

/-- Actual scalar and complementary-coordinate events force the radial event.
The dimension requirement is explicit; no Brownian probability is an input. -/
theorem brownian_scalar_transverse_imply_radial
    (B : ι → ℝ≥0 → Ω → ℝ) (i₀ : ι) {σ r L δ h κ M H : ℝ} {T : ℝ≥0}
    (hσ : 0 < σ) (hL : 0 < L) (hδ : 0 < δ) (hh : 0 < h)
    (hM : 0 ≤ M) (hκ : 16 * M ≤ κ) (hH : 0 ≤ H)
    (hδh : δ ≤ h) (hdh : (Fintype.card ι : ℝ) * h ≤ L)
    (hd : 9 + 2 * κ * H ≤ Fintype.card ι)
    (hT : (T : ℝ) ≤ H * h ^ 2 / σ ^ 2) (hr : L / 2 ≤ r) (hrδ : r ≤ L - δ) :
    brownianScaledStrip (B i₀) σ δ h (κ * Fintype.card ι * σ ^ 2 / L) T ∩
      brownianLinearEnvelope (fun (j : {j : ι // j ≠ i₀}) s ω ↦ σ * B j s ω)
        (δ * L / 8) (16 * M * Fintype.card {j : ι // j ≠ i₀} * σ ^ 2) T ⊆
      brownianAxisRadialEvent B i₀ σ r L δ h T := by
  have hκ0 : 0 ≤ κ := by linarith
  have hd9 : (9 : ℝ) ≤ Fintype.card ι := by nlinarith [mul_nonneg hκ0 hH]
  have hhL : 9 * h ≤ L := (mul_le_mul_of_nonneg_right hd9 hh.le).trans hdh
  have houter : 0 ≤ L - δ / 4 := by linarith
  have hterminal : 0 ≤ L - 2 * h := by linarith
  have hmcard : (Fintype.card {j : ι // j ≠ i₀} : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_subtype_le (fun j : ι ↦ j ≠ i₀)
  intro ω hω
  have hz (s : ℝ≥0) (hs : s ≤ T) :
      (∑ j : {j : ι // j ≠ i₀}, (σ * B j s ω) ^ 2) ≤
        δ * L / 8 + 16 * M * Fintype.card ι * σ ^ 2 * s := by
    have hzm := hω.2 s ⟨zero_le, hs⟩
    have hc := mul_le_mul_of_nonneg_right hmcard
      (by positivity : 0 ≤ 16 * M * σ ^ 2 * (s : ℝ))
    dsimp only [brownianLinearEnvelope, mem_ofPred_eq] at hzm
    nlinarith
  have heval (s : ℝ≥0) :
      r + δ / 2 - (δ / 2 - σ * B i₀ s ω - (κ * Fintype.card ι * σ ^ 2 / L) * s) -
        κ * Fintype.card ι * σ ^ 2 * s / L = r + σ * B i₀ s ω := by ring
  constructor
  · intro s hs
    have hy := hω.1.1 s hs
    have htime : (s : ℝ) ≤ H * h ^ 2 / σ ^ 2 := (show (s : ℝ) ≤ T from hs.2).trans hT
    have hsq := radial_strip_outer hL hδ hh hM hκ hH hσ s.coe_nonneg hδh hdh hd
      htime hy.1.le hy.2.le hr hrδ (hz s hs.2)
    rw [heval, ← brownianAxisPosition_norm_sq] at hsq
    exact (sq_lt_sq₀ (norm_nonneg _) houter).mp hsq
  · have hy := hω.1.2
    have hupper : δ / 2 - σ * B i₀ T ω - (κ * Fintype.card ι * σ ^ 2 / L) * T ≤ 4 * h := by
      linarith [hy.2]
    have hsq := radial_strip_terminal hL hδ hh hM hκ hH hσ T.coe_nonneg hδh hdh hd
      hT hy.1 hupper hr hrδ (hz T le_rfl)
    rw [heval, ← brownianAxisPosition_norm_sq] at hsq
    exact (sq_lt_sq₀ (norm_nonneg _) hterminal).mp hsq

end Capacity
