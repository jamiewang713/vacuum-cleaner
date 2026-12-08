import Capacity.GoodCellSuccessTransfer
import Capacity.ThickenedRelaxation

/-! The chosen capacity buffer. Generic results retain the explicit `a` field;
the manuscript specializes it by this deterministic parameter construction.
No stochastic assumption or extra restriction on admissible scales is added. -/

noncomputable section

open MeasureTheory Set Metric

namespace Capacity.Parameters

def withCapacityBuffer {d : ℕ} (p : Parameters d) : Parameters d :=
  { p with a := p.L / (5 * (d : ℝ)) }

theorem withCapacityBuffer_admissible {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) : p.withCapacityBuffer.AdmissibleScales := hp

theorem chosen_buffer_bounds {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) :
    0 < p.withCapacityBuffer.a ∧ p.withCapacityBuffer.a ≤ p.L / d ∧
      p.L / 2 ≤ p.L - p.withCapacityBuffer.a := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hdpos : (0 : ℝ) < d := by linarith
  have hLpos : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L hp)
  change 0 < p.L / (5 * (d : ℝ)) ∧ _
  refine ⟨by positivity, ?_, ?_⟩
  · change p.L / (5 * (d : ℝ)) ≤ p.L / d
    exact div_le_div_of_nonneg_left hLpos.le hdpos (by linarith)
  · change p.L / 2 ≤ p.L - p.L / (5 * (d : ℝ))
    have h := div_le_div_of_nonneg_left hLpos.le (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ 5 * (d : ℝ))
    linarith

theorem chosen_buffer_tested_iff {d : ℕ} (p : Parameters d) (hd : 0 < d) :
    inductionMinRadius d ≤ p.withCapacityBuffer.a ↔
      500 * (d : ℝ) * Real.sqrt d ≤ p.L := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  change 100 * Real.sqrt d ≤ p.L / (5 * (d : ℝ)) ↔ _
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (d : ℝ))]
  ring_nf

/-- The three success conclusions now need no separate bound on the buffer.
The entrance and displacement premises remain explicit proof obligations. -/
theorem chosen_buffer_goodCellAccess {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (U V : Path d) {A : Set (Space d)}
    (hstart : U 0 ∈ A) (hlocal : U 0 ∈ p.countingLocalBall)
    (hesc : V ∈ p.withCapacityBuffer.escapeEvent (p.withCapacityBuffer.obstacle A))
    (σ : ℕ) (hσ : (σ : ℝ) ≤ p.r ^ 2 / 16)
    (hentrance : ∀ k : ℕ, 1 ≤ k → k ≤ σ → U k ∉ A)
    (hclose : ∀ s : ℕ, 1 ≤ s → ((σ + s : ℕ) : ℝ) ≤ 2 * p.R ^ 2 →
      dist (U (σ + s)) (V s) ≤ p.L - 199 * p.L / (200 * (d : ℝ)) +
        (2 * (σ : ℝ) + s) ^ (3 * p.xi)) :
    U ∈ p.withCapacityBuffer.goodCellAccessEvent A :=
  p.withCapacityBuffer.goodCellAccessEvent_of_coupled_escape hp le_rfl U V
    hstart hlocal hesc σ hσ hentrance hclose

end Capacity.Parameters
