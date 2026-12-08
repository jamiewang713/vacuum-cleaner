import Capacity.GoodCellStatements
import Capacity.GoodCellHistoryAvoidance
import Capacity.GoodCellOccupation

/-! The deterministic implication into the exact Lemma 6 success event.
All three conclusions needed by Lemma 7 are included. FreshCellAccess and
Lemma6 prove the first-visit probability under the explicit comparison
hypotheses; this deterministic implication introduces no model axiom. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Parameters

theorem goodCellAccessEvent_of_coupled_escape {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (ha : p.a ≤ p.L / (5 * (d : ℝ)))
    (U V : Path d) {A : Set (Space d)} (hstart : U 0 ∈ A)
    (hlocal : U 0 ∈ p.countingLocalBall) (hesc : V ∈ p.escapeEvent (p.obstacle A))
    (σ : ℕ) (hσ : (σ : ℝ) ≤ p.r ^ 2 / 16)
    (hentrance : ∀ k : ℕ, 1 ≤ k → k ≤ σ → U k ∉ A)
    (hclose : ∀ s : ℕ, 1 ≤ s → ((σ + s : ℕ) : ℝ) ≤ 2 * p.R ^ 2 →
      dist (U (σ + s)) (V s) ≤ p.L - 199 * p.L / (200 * (d : ℝ)) +
        (2 * (σ : ℝ) + s) ^ (3 * p.xi)) :
    U ∈ p.goodCellAccessEvent A := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hLpos : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L hp)
  have hr1 := (p.admissible_scale_bounds hp).1
  have hR4 := (p.admissible_scale_bounds hp).2.2.2
  have haL : p.a ≤ p.L := ha.trans (div_le_self hLpos.le (by nlinarith))
  have hanchor : U 0 ∈ p.obstacle A :=
    mem_cthickening_of_dist_le (U 0) (U 0) (p.L - p.a) A hstart
      (by simpa only [dist_self] using sub_nonneg.mpr haL)
  have hrough (s : ℕ) (hs : 1 ≤ s) (hsH : ((σ + s : ℕ) : ℝ) ≤ 2 * p.R ^ 2) :
      dist (U (σ + s)) (V s) ≤ p.L + (2 * (σ : ℝ) + s) ^ (3 * p.xi) := by
    have he := hclose s hs hsH
    have hmargin : 0 ≤ 199 * p.L / (200 * (d : ℝ)) := by positivity
    linarith
  have havoid := p.coupled_escape_history_avoidance hp ha U V hesc σ hσ hclose
  have hreturn := p.coupled_escape_local_exclusion hp U V hanchor hlocal hesc σ
    (by nlinarith [sq_nonneg p.r]) (fun s hs hsH => hrough s
      (by exact_mod_cast (show (1 : ℝ) ≤ s by nlinarith)) hsH)
  have hoccup := p.coupled_escape_occupation hp U V hesc σ hσ
    (fun s hs hsH => hrough s
      (by exact_mod_cast (show (1 : ℝ) ≤ s by nlinarith)) hsH)
  refine ⟨?_, ?_, hoccup⟩
  · intro k hk hkH
    by_cases hks : k ≤ σ
    · exact hentrance k hk hks
    · have hσk : σ ≤ k := by omega
      have heq : σ + (k - σ) = k := Nat.add_sub_of_le hσk
      have hH : ((σ + (k - σ) : ℕ) : ℝ) ≤ 2 * p.R ^ 2 := by
        rw [heq]
        exact (by exact_mod_cast hkH : (k : ℝ) ≤ (⌊2 * p.R ^ 2⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      simpa only [heq] using havoid (k - σ) (by omega) hH
  · intro k hk hkH
    simp only [zero_add] at hk hkH
    apply hreturn k
    · exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
    · exact (by exact_mod_cast hkH : (k : ℝ) ≤ (⌊2 * p.R ^ 2⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))

end Capacity.Parameters
