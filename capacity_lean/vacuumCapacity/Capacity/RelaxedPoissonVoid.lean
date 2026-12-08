import Capacity.FinitePoissonExploration
import Capacity.ThickenedRelaxation

/-! The Poisson void cost supplied by thickened relaxation.

This is proved for fixed windows, and for their finite-count observation branches.
Applying it to a cleaner history still requires identifying its exploration law.
-/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace Capacity

def freshBallWindow {d : ℕ} (A : Set (Space d)) (hA : MeasurableSet A)
    (z : Space d) (ρ : ℝ) : PoissonWindow d :=
  ⟨ball z ρ \ A, isOpen_ball.measurableSet.diff hA,
    isBounded_ball.subset sdiff_subset⟩

theorem ThickLocallyRelaxed.fresh_volume_real {d : ℕ} (hd : 0 < d)
    {A : Set (Space d)} {z : Space d} {r ρ : ℝ} (h : ThickLocallyRelaxed A z r)
    (hρ : inductionMinRadius d ≤ ρ) (hρr : ρ ≤ r) :
    (volume (ball z ρ)).toReal / 2 ≤ (volume (ball z ρ \ A)).toReal := by
  have hfin : volume (ball z ρ \ A) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
  simpa using ENNReal.toReal_mono hfin (h.fresh_volume hd hρ hρr)

/-- The half-ball exponent follows from the retained thickened relaxation test. -/
theorem UnitPoissonCountLaw.relaxed_fresh_ball_void_le {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {A : Set (Space d)} (hA : MeasurableSet A) {z : Space d} {r ρ : ℝ}
    (hrelaxed : ThickLocallyRelaxed A z r)
    (hρ : inductionMinRadius d ≤ ρ) (hρr : ρ ≤ r) :
    μ {ω | Disjoint (config ω).1 (ball z ρ \ A)} ≤
      ENNReal.ofReal (Real.exp (-(volume (ball z ρ)).toReal / 2)) := by
  have hvoid := hProcess.void_probability (freshBallWindow A hA z ρ)
  change μ {ω | Disjoint (config ω).1 (ball z ρ \ A)} =
    ENNReal.ofReal (Real.exp (-(volume (ball z ρ \ A)).toReal)) at hvoid
  rw [hvoid]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h := hrelaxed.fresh_volume_real hd hρ hρr
  change -(volume (ball z ρ \ A)).toReal ≤ -(volume (ball z ρ)).toReal / 2
  linarith

/-- On an allowed finite observation branch, the same cost is multiplied by the
probability of that branch. Independence is derived from the Poisson count laws. -/
theorem UnitPoissonCountLaw.relaxed_void_inter_observation_le
    {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (E : Fin n → PoissonWindow d)
    (hE : Pairwise (fun i j => Disjoint (E i).1 (E j).1))
    (j : Fin n) (I : Finset (Fin n)) (hj : j ∉ I)
    (B : Set (I → ℕ)) (hB : MeasurableSet B)
    {A : Set (Space d)} {z : Space d} {r ρ : ℝ}
    (hwindow : (E j).1 = ball z ρ \ A) (hrelaxed : ThickLocallyRelaxed A z r)
    (hρ : inductionMinRadius d ≤ ρ) (hρr : ρ ≤ r) :
    μ ({ω | Disjoint (config ω).1 (ball z ρ \ A)} ∩
      (observedCounts config E I ⁻¹' B)) ≤
      ENNReal.ofReal (Real.exp (-(volume (ball z ρ)).toReal / 2)) *
        μ (observedCounts config E I ⁻¹' B) := by
  rw [← hwindow, hProcess.void_inter_observation E hE j I hj B hB]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [hwindow]
  have h := hrelaxed.fresh_volume_real hd hρ hρr
  linarith

end Capacity
