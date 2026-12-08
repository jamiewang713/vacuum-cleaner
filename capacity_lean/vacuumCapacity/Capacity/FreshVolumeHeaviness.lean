import Capacity.FreshVolumeJump
import Capacity.DemonSearchTail

/-! Relate fresh-volume deficits to the retained geometric heaviness test.
The numerical threshold must be at most half the tested ball volume; no
all-times relaxation assumption is introduced. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem closed_fresh_volume_half_of_not_heavy {d : ℕ} {A : Set (Space d)}
    {z : Space d} {ρ : ℝ} {h : ℝ → ℝ≥0∞} (hn : ¬ HeavyIn h A z ρ)
    (hh : h ρ ≤ volume (ball (0 : Space d) ρ) / 2) :
    (volume (ball (0 : Space d) ρ)).toReal / 2 ≤ (volume (ball z ρ \ closure A)).toReal := by
  have hn' : ¬ HeavyIn h (closure A) z ρ := by
    simpa only [HeavyIn, cthickening_closure] using hn
  have hh' : h ρ ≤ volume (ball z ρ) / 2 := by
    simpa only [Measure.addHaar_ball_center volume z] using hh
  have hvol := fresh_volume_half_le_of_not_heavy hn' hh'
  have hfin : volume (ball z ρ \ closure A) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
  have hr := ENNReal.toReal_mono hfin hvol
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat, Measure.addHaar_ball_center volume z] using hr

theorem freshJumpVolume_half_of_not_heavy {d : ℕ} (v : Path d) (n : ℕ)
    {ρ : ℝ} {h : ℝ → ℝ≥0∞} (hn : ¬ HeavyIn h (pathHistory v n) (v n) ρ)
    (hh : h ρ ≤ volume (ball (0 : Space d) ρ) / 2) :
    (volume (ball (0 : Space d) ρ)).toReal / 2 ≤ freshJumpVolume n ρ v :=
  closed_fresh_volume_half_of_not_heavy hn hh

def heavyJumpWindow {d : ℕ} (h : ℝ → ℝ≥0∞) (b N : ℕ) (ρ : ℝ) : Set (Path d) :=
  {v | ∃ i < N, HeavyIn h (pathHistory v (b + i)) (v (b + i)) ρ}

theorem freshVolumeDeficit_subset_heavy_window {d : ℕ} (h : ℝ → ℝ≥0∞)
    (b N : ℕ) (ρ : ℝ) (hh : h ρ ≤ volume (ball (0 : Space d) ρ) / 2) :
    freshVolumeDeficit (d := d) b N ρ ((volume (ball (0 : Space d) ρ)).toReal / 2) ⊆
      heavyJumpWindow h b N ρ := by
  rintro v ⟨i, hi, hv⟩
  refine ⟨i, hi, ?_⟩
  by_contra hn
  exact (not_lt_of_ge (freshJumpVolume_half_of_not_heavy v (b + i) hn hh)) hv

theorem UnitPoissonCountLaw.jump_window_le_heavy_event
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (h : ℝ → ℝ≥0∞) (b N : ℕ) (ρ : ℝ)
    (hh : h ρ ≤ volume (ball (0 : Space d) ρ) / 2) :
    poissonGreedyLaw μ config start (jumpWindow b N ρ) ≤
      poissonGreedyLaw μ config start (heavyJumpWindow h b N ρ) +
        (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) := by
  have ht := hProcess.jump_window_le_fresh_volume_deficit hc hd start b N ρ
    ((volume (ball (0 : Space d) ρ)).toReal / 2)
  simpa only [neg_div] using ht.trans (add_le_add
    (measure_mono (freshVolumeDeficit_subset_heavy_window h b N ρ hh)) le_rfl)

/-- Non-heaviness is tested at the demon's chosen center, and includes all
outside-centered old balls. The result concerns the next search radius. -/
theorem UnitPoissonCountLaw.demon_nonheavy_search_tail_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) (ρ : ℝ) (h : ℝ → ℝ≥0∞)
    (hh : h ρ ≤ volume (ball (0 : Space d) ρ) / 2) :
    (ν.prod μ) {p | (let o := Demon.observation config π start n p
      ¬ HeavyIn h (Demon.history o.2 n) (Demon.center π n o.1 o.2) ρ) ∧
      ρ ≤ Demon.searchRadius config π start n p} ≤
        ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) := by
  have ht := hProcess.demon_fresh_volume_search_tail_le hc hd ν π hD start n ρ
    ((volume (ball (0 : Space d) ρ)).toReal / 2)
  refine (measure_mono ?_).trans (by simpa only [neg_div] using ht)
  intro p hp
  exact ⟨closed_fresh_volume_half_of_not_heavy hp.1 hh, hp.2⟩

end Capacity
