import Capacity.PoissonOutsideInformation
import Capacity.FinitePoissonJumps

/-! Countable choices of fresh windows, using their full exterior count information.
Candidate windows may overlap. The branch selecting each window must be measurable
using counts outside that window; this is a property to prove for a concrete exploration. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace Capacity

theorem UnitPoissonCountLaw.countable_selected_void_le {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (F : ι → PoissonWindow d)
    (B : ι → Set Ω) (hB : ∀ i, MeasurableSet[outsideInformation config (F i)] (B i))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (v : ℝ) (hv : ∀ i, v ≤ (volume (F i).1).toReal) :
    μ (⋃ i, {ω | Disjoint (config ω).1 (F i).1} ∩ B i) ≤
      ENNReal.ofReal (Real.exp (-v)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hmass : (∑' i, μ (B i)) ≤ 1 := by
    simpa using tsum_measure_le_measure_univ
      (fun i => hProcess.outside_event_nullMeasurable (F i) (hB i))
      (fun _ _ hij => (hdisj hij).aedisjoint (μ := μ))
  calc
    _ ≤ ∑' i, μ ({ω | Disjoint (config ω).1 (F i).1} ∩ B i) := measure_iUnion_le _
    _ = ∑' i, ENNReal.ofReal (Real.exp (-(volume (F i).1).toReal)) * μ (B i) := by
      apply tsum_congr
      intro i
      exact hProcess.void_inter_outside_event (F i) (hB i)
    _ ≤ ∑' i, ENNReal.ofReal (Real.exp (-v)) * μ (B i) := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (neg_le_neg (hv i)))) _
    _ = ENNReal.ofReal (Real.exp (-v)) * ∑' i, μ (B i) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (-v)) * 1 := mul_le_mul_right hmass _
    _ = _ := mul_one _

/-- The selected step number may also depend on the branch. No mutual disjointness
of the spatial windows is needed, only disjointness of the selection events. -/
theorem UnitPoissonCountLaw.countable_selected_relaxed_jump_le {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (F : ι → PoissonWindow d) (B : ι → Set Ω)
    (hB : ∀ i, MeasurableSet[outsideInformation config (F i)] (B i))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (start : Ω → Space d) (n : ι → ℕ) (A : ι → Set (Space d))
    (z : ι → Space d) (r ρ : ι → ℝ)
    (hwindow : ∀ i, (F i).1 = ball (z i) (ρ i) \ A i)
    (hrelaxed : ∀ i, ThickLocallyRelaxed (A i) (z i) (r i))
    (hρ : ∀ i, inductionMinRadius d ≤ ρ i) (hρr : ∀ i, ρ i ≤ r i)
    (v : ℝ) (hv : ∀ i, v ≤ (volume (ball (z i) (ρ i))).toReal / 2) :
    μ (⋃ i, freshBallReachEvent config start (n i) (A i) (z i) (ρ i) ∩ B i) ≤
      ENNReal.ofReal (Real.exp (-v)) := by
  have hsub : (⋃ i, freshBallReachEvent config start (n i) (A i) (z i) (ρ i) ∩ B i) ≤ᵐ[μ]
      ⋃ i, {ω | Disjoint (config ω).1 (F i).1} ∩ B i := by
    filter_upwards [hProcess.ae_infinite hd] with ω hinfinite
    intro hω
    obtain ⟨i, hi⟩ := mem_iUnion.mp hω
    refine mem_iUnion.mpr ⟨i, ?_, hi.2⟩
    rw [hwindow i]
    exact greedy_reaches_past_ball_empty (config ω).2 hinfinite (start ω) (n i) (z i) hi.1.1 hi.1.2
  refine (measure_mono_ae hsub).trans (hProcess.countable_selected_void_le F B hB hdisj v ?_)
  intro i
  rw [hwindow i]
  exact (hv i).trans ((hrelaxed i).fresh_volume_real hd (hρ i) (hρr i))

end Capacity
