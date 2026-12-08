import Capacity.DemonLocalRadialDensity
import Capacity.DemonOccupancyGrowth

/-! A finite spatial covering transfers local demon window-density bounds
to global radial good-time density. The only unconditional exceptional
event is the previously proved Poisson occupancy jump event. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity
namespace Demon

/-- Local density error for an inner radius-R ball and an exterior demon
outside the concentric radius-2R ball, evaluated on its actual fixed PPP. -/
def gridRadialDensityProbability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (start : Space d)
    (m n N L T : ℕ) (R ρ M : ℝ) (v V : ℝ≥0∞) (k : Fin d → ℤ) : ℝ≥0∞ :=
  ((Measure.dirac ()).prod μ)
    {p | (observation config (stay (ball (occupancyGridCenter start R k) (2 * R)) Unit)
      start m p).2 ∈ localRadialDensityFailure (ball (occupancyGridCenter start R k) R)
        n N L T R ρ M v V}

end Demon

theorem UnitPoissonCountLaw.radial_density_le_grid_demons
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n N L T m Q : ℕ) (hm : n + (T + L) ≤ m)
    {R ρ M J : ℝ} {v V ε : ℝ≥0∞} (hR : 0 < R) (hM : 0 ≤ M) (hJ : 0 < J)
    (hscale : (m : ℝ) * J ≤ (Q : ℝ) * R)
    (hvolume : (2 * (m : ℝ≥0∞) + 1) * volume (ball (0 : Space d) (Real.sqrt d + J)) ≤
      ENNReal.ofReal (M * R ^ ((d : ℝ) / 2)))
    (hlocal : ∀ k ∈ occupancyGridIndices d Q,
      Demon.gridRadialDensityProbability μ config start m n N L T R ρ M v V k ≤ ε) :
    poissonGreedyLaw μ config start
      {w | (w, w) ∈ Demon.radialGeometryDensityFailure n N L T ρ M v V} ≤
      occupancyJumpError d m J + ((4 * d * Q + 3 : ℕ) : ℝ≥0∞) ^ d * ε := by
  have hcover : ∀ z ∈ closedBall start ((m : ℝ) * J),
      ∃ k ∈ occupancyGridIndices d Q, z ∈ ball (occupancyGridCenter start R k) R := by
    intro z hz
    obtain ⟨k, hk, hdist⟩ := occupancyGrid_center_covers hd start Q hR z
      ((closedBall_subset_closedBall hscale) hz)
    exact ⟨k, hk, show dist z (occupancyGridCenter start R k) < R by linarith⟩
  apply (hProcess.radial_density_le_local_demons hc hd start n N L T m hm hR.le hM hJ hvolume
    (occupancyGridIndices d Q) (fun k => ball (occupancyGridCenter start R k) R)
    (fun k => ball (occupancyGridCenter start R k) (2 * R))
    (fun _ _ => isOpen_ball.measurableSet) (fun _ _ => isOpen_ball.measurableSet) hcover).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _k ∈ occupancyGridIndices d Q, ε := Finset.sum_le_sum hlocal
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, occupancyGridIndices_card, Nat.cast_pow]

/-- Cleaner analogue of the covering step in once.pdf Lemma 3.2, with an
explicit polynomial number of local domains. The local error is a premise,
not a consequence of the literal every-time H2 in the manuscript. -/
theorem UnitPoissonCountLaw.radial_density_eventually_le_grid_demons
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 9 ≤ d)
    (start : Space d) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M)
    (hvol : volume (ball (0 : Space d) ρ) = d) :
    ∀ᶠ m : ℕ in atTop, ∀ (n N L T : ℕ), n + (T + L) ≤ m →
      ∀ (v V ε : ℝ≥0∞),
      (∀ k ∈ occupancyGridIndices d m,
        Demon.gridRadialDensityProbability μ config start m n N L T (Real.sqrt m) ρ M v V k ≤ ε) →
      poissonGreedyLaw μ config start
        {w | (w, w) ∈ Demon.radialGeometryDensityFailure n N L T ρ M v V} ≤
        ENNReal.ofReal (occupancyJumpEnvelope d m) +
          ((4 * d * m + 3 : ℕ) : ℝ≥0∞) ^ d * ε := by
  filter_upwards [occupancy_history_envelope_eventually_le_sqrt_growth hd hρ.le hM,
    occupancyJumpRadius_eventually_le_sqrt (by omega : 3 ≤ d) ρ, eventually_ge_atTop 1]
    with m hmass hscale hm n N L T hwindow v V ε hlocal
  have hm0 : 0 < m := by omega
  have hR : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm0)
  have h := hProcess.radial_density_le_grid_demons hc (by omega) start n N L T m m
    hwindow hR hM.le (occupancyJumpRadius_pos d hm0 hρ)
    (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg m)) hmass hlocal
  apply h.trans (add_le_add _ le_rfl)
  apply occupancyJumpError_le_envelope
  rw [occupancyJumpRadius_half_volume (by omega) hm0 hvol, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  nlinarith [show (0 : ℝ) ≤ m by positivity]

end Capacity
