import Capacity.EarlyGrowthClearance
import Capacity.GrowthClearance
import Capacity.RemoteGrowthScales
import Capacity.RemoteBufferedRoute

/-! A full finite-horizon remote encounter bound, with all numerical radius conditions
discharged on the original scales. The thickened-volume premise remains explicit: applying
this to the stopped history requires deriving it from the actual stopping rule. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Parameters

def remoteGrowthError {d : ℕ} (p : Parameters d) (C M : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (p.r ^ 2) * (ENNReal.ofReal C * ENNReal.ofReal M *
    ENNReal.ofReal (earlyGrowthCoefficient d (p.r / 8) (6 * p.L))) +
  (ENNReal.ofReal C * ENNReal.ofReal M *
    ENNReal.ofReal (growthClearanceCoefficient d (3 * p.L))) *
    ENNReal.ofReal ((p.r ^ 2 / 4) ^ (1 - growthClearanceExponent d) /
      (growthClearanceExponent d - 1))

theorem remote_early_growth_failure_le {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)]
    (hu : u ∈ ball p.x (2 * p.r)) (B : Set (Space d))
    (hB : B ⊆ (ball p.x (3 * p.r))ᶜ) {M : ℝ} (hM : 0 ≤ M)
    (hmass : ∀ ρ : ℝ, p.r / 8 ≤ ρ →
      volume (cthickening (Real.sqrt d) B ∩ ball u ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    law u {w | ∃ i ∈ Finset.range ⌊p.r ^ 2 / 2⌋₊,
      w (i + 1) ∈ cthickening (p.L + 2 * ((i + 1 : ℕ) : ℝ) ^ (4 * p.xi)) B} ≤
      ENNReal.ofReal (p.r ^ 2) * (ENNReal.ofReal C * ENNReal.ofReal M *
        ENNReal.ofReal (earlyGrowthCoefficient d (p.r / 8) (6 * p.L))) := by
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hNr : (⌊p.r ^ 2 / 2⌋₊ : ℝ) ≤ p.r ^ 2 / 2 := Nat.floor_le (by positivity)
  have hNT : (⌊p.r ^ 2 / 2⌋₊ : ℝ) < p.T := hNr.trans_lt (p.r_sq_half_lt_T hp)
  have hbase := hH1.early_separated_growth_failure_le (by omega) u B
    (fun n => p.L + 2 * (n : ℝ) ^ (4 * p.xi)) hNT
    (by positivity : 0 < p.r / 8) (p.remote_growth_radius_bounds hp hd).2.1 hM
    (fun _n _ _ => by have hL := (p.admissible_scale_bounds hp).2.1; positivity)
    (fun n _ hn => p.remote_growth_early_radius hp hd
      (by
        have hnR : (n : ℝ) ≤ ⌊p.r ^ 2 / 2⌋₊ := by exact_mod_cast hn
        nlinarith))
    (p.remote_thickening_separation hp hd hu B hB) hmass
  apply hbase.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Late clearance requires growth, but no spatial separation of the obstacle. -/
theorem buffered_growth_clearance_failure_le {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] (B : Set (Space d))
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ∀ ρ : ℝ, p.r / 8 ≤ ρ →
      volume (cthickening (Real.sqrt d) B ∩ ball u ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    law u (p.bufferedClearanceFailure B) ≤
      (ENNReal.ofReal C * ENNReal.ofReal M *
        ENNReal.ofReal (growthClearanceCoefficient d (3 * p.L))) *
        ENNReal.ofReal ((p.r ^ 2 / 4) ^ (1 - growthClearanceExponent d) /
          (growthClearanceExponent d - 1)) := by
  obtain ⟨N, H, hN, hNr, hT, hindices⟩ := p.exists_late_window_indices hp
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hL : 0 ≤ p.L := zero_le_one.trans (p.admissible_scale_bounds hp).2.1
  have hsqrt : p.r / 8 ≤ Real.sqrt (N : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ (N : ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hsub : p.bufferedClearanceFailure B ⊆ {w | ∃ i ∈ Finset.range H,
      w (i + N + 1) ∈ cthickening
        ((3 * p.L) * ((i + N + 1 : ℕ) : ℝ) ^ (4 * p.xi)) B} := by
    rintro w ⟨n, hnlo, hnhi, hnB⟩
    obtain ⟨i, hi, rfl⟩ := hindices n hnlo hnhi
    exact ⟨i, hi, cthickening_mono (p.buffered_clearance_radius_le_scaled hp (by omega)) B hnB⟩
  have hbase := hH1.late_growth_clearance_failure_le (by omega) u B
    (by positivity : 0 ≤ 3 * p.L) hM hN hT (p.remote_growth_late_radius hp hd hNr)
    (fun ρ hρ => hmass ρ (hsqrt.trans hρ))
  have hη := growthClearanceExponent_gt_one (show 8 ≤ d by omega)
  have htail : (N : ℝ) ^ (1 - growthClearanceExponent d) / (growthClearanceExponent d - 1) ≤
      (p.r ^ 2 / 4) ^ (1 - growthClearanceExponent d) / (growthClearanceExponent d - 1) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hNr (by linarith))
      (by linarith)
  exact ((measure_mono hsub).trans hbase).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal htail) _)

/-- All positive observation times below T, including the entire expanding buffer. -/
theorem remoteBufferedInteraction_le_of_growth {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)]
    (hu : u ∈ ball p.x (2 * p.r)) (B : Set (Space d))
    (hB : B ⊆ (ball p.x (3 * p.r))ᶜ) {M : ℝ} (hM : 0 ≤ M)
    (hmass : ∀ ρ : ℝ, p.r / 8 ≤ ρ →
      volume (cthickening (Real.sqrt d) B ∩ ball u ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    law u (p.remoteBufferedInteraction B) ≤ p.remoteGrowthError C M := by
  let E := {w : Path d | ∃ i ∈ Finset.range ⌊p.r ^ 2 / 2⌋₊,
    w (i + 1) ∈ cthickening (p.L + 2 * ((i + 1 : ℕ) : ℝ) ^ (4 * p.xi)) B}
  have hsub : p.remoteBufferedInteraction B ⊆ E ∪ p.bufferedClearanceFailure B := by
    rintro w ⟨n, hn, hmem⟩
    obtain ⟨hn0, hnT⟩ := Finset.mem_Ioo.mp hn
    by_cases hlate : ⌊p.r ^ 2 / 2⌋₊ ≤ n
    · exact Or.inr ⟨n, hlate, Nat.lt_ceil.mp hnT, hmem⟩
    · apply Or.inl
      refine ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩
      simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hmem
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (p.remote_early_growth_failure_le hp hd hH1 u hu B hB hM hmass)
      (p.buffered_growth_clearance_failure_le hp hd hH1 u B hM hmass)))

/-- The common route pays the total remote error once, before candidate exits are counted. -/
theorem robust_route_le_full_add_growth_error {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)]
    (hu : u ∈ ball p.x (2 * p.r)) (A B : Set (Space d))
    (hB : B ⊆ (ball p.x (3 * p.r))ᶜ) {M : ℝ} (hM : 0 ≤ M)
    (hmass : ∀ ρ : ℝ, p.r / 8 ≤ ρ →
      volume (cthickening (Real.sqrt d) B ∩ ball u ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    law u (p.robustBufferedRoute A) ≤
      law u (p.robustBufferedRoute (A ∪ B)) + p.remoteGrowthError C M := by
  have hsub : p.robustBufferedRoute A ⊆
      p.robustBufferedRoute (A ∪ B) ∪ p.remoteBufferedInteraction B := by
    intro w hw
    by_cases hremote : w ∈ p.remoteBufferedInteraction B
    · exact Or.inr hremote
    · exact Or.inl (p.robustBufferedRoute_union_of_no_remote hp A B ⟨hw, hremote⟩)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (p.remoteBufferedInteraction_le_of_growth hp hd hH1 u hu B hB hM hmass)))

end Capacity.Parameters
