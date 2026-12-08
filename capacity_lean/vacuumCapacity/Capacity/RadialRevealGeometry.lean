import Capacity.PoissonNoTies
import Mathlib.MeasureTheory.Integral.Indicator

/-! Geometry for shrinking the radial mesh in the marked Poisson reveal.
Volume convergence allows arbitrary measurable marks; local finiteness and
radial uniqueness isolate the actual first point. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Classical
namespace Capacity

theorem tendsto_marked_closedBall_volume {d : ℕ} (hd : 0 < d)
    (w : Space d) {M : Set (Space d)} (hM : MeasurableSet M)
    {r : ℝ} {radii : ℕ → ℝ} (hr : Tendsto radii atTop (𝓝 r)) :
    Tendsto (fun n => volume (closedBall w (radii n) ∩ M)) atTop
      (𝓝 (volume (ball w r ∩ M))) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply tendsto_measure_of_ae_tendsto_indicator atTop (measurableSet_ball.inter hM)
    (fun _ => measurableSet_closedBall.inter hM) measurableSet_closedBall
    (measure_closedBall_lt_top (μ := volume) (x := w) (r := r + 1)).ne
  · filter_upwards [hr.eventually (eventually_lt_nhds (show r < r + 1 by linarith))] with n hn
    exact inter_subset_left.trans (closedBall_subset_closedBall hn.le)
  · have hs : ∀ᵐ z : Space d ∂volume, z ∉ sphere w r :=
      measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume w r)
    filter_upwards [hs] with z hz
    have hne : dist z w ≠ r := hz
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hr.eventually (eventually_gt_nhds hlt)] with n hn
      simp only [mem_inter_iff, mem_closedBall, mem_ball]
      exact and_congr_left (fun _ => iff_of_true hn.le hlt)
    · filter_upwards [hr.eventually (eventually_lt_nhds hgt)] with n hn
      simp only [mem_inter_iff, mem_closedBall, mem_ball]
      exact and_congr_left (fun _ => iff_of_false (not_le.mpr hn) (not_lt.mpr hgt.le))

/-- A unique nearest point of a locally finite configuration is the only
point in a slightly larger closed ball. -/
theorem exists_isolating_first_radius {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) (w : Space d) {z : Space d} (hz : z ∈ S)
    (hmin : ∀ y ∈ S, dist w z ≤ dist w y) (hinj : Set.InjOn (dist w) S) :
    ∃ ε : ℝ, 0 < ε ∧ S ∩ closedBall w (dist w z + ε) = {z} := by
  let F := (S ∩ closedBall w (dist w z + 1)) \ {z}
  have hfin : F.Finite := (hS w (dist w z + 1)).sdiff
  have hstrict (y : Space d) (hy : y ∈ F) : dist w z < dist w y := by
    apply lt_of_le_of_ne (hmin y hy.1.1)
    intro heq
    exact hy.2 (hinj hy.1.1 hz heq.symm)
  by_cases hne : F.Nonempty
  · obtain ⟨y, hy, hymin⟩ := Set.exists_min_image F (dist w) hfin hne
    let ε := min 1 ((dist w y - dist w z) / 2)
    have hε : 0 < ε := lt_min zero_lt_one (by linarith [hstrict y hy])
    refine ⟨ε, hε, ?_⟩
    ext u
    constructor
    · intro hu
      by_contra huz
      have hdist : dist w u ≤ dist w z + ε := by simpa [dist_comm] using hu.2
      have huF : u ∈ F := ⟨⟨hu.1, by
        change dist u w ≤ _
        rw [dist_comm]
        exact hdist.trans (add_le_add_right (min_le_left _ _) _)⟩, huz⟩
      have hnear := hymin u huF
      have hεle : ε ≤ (dist w y - dist w z) / 2 := min_le_right _ _
      linarith [hstrict y hy]
    · intro hu
      subst u
      exact ⟨hz, by change dist z w ≤ _; rw [dist_comm]; linarith⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    ext u
    constructor
    · intro hu
      by_contra huz
      exact hne ⟨u, hu, huz⟩
    · intro hu
      subst u
      exact ⟨hz, by change dist z w ≤ _; rw [dist_comm]; linarith⟩

/-- Approximating radii above the first-point radius eventually see exactly
that point, for every mark, without continuity assumptions on the mark. -/
theorem marked_count_eventually_first_point {d : ℕ} (q : Configuration d)
    (w : Space d) {z : Space d} (hz : z ∈ q.1)
    (hmin : ∀ y ∈ q.1, dist w z ≤ dist w y) (hinj : Set.InjOn (dist w) q.1)
    {radii : ℕ → ℝ} (hr : Tendsto radii atTop (𝓝 (dist w z)))
    (hge : ∀ᶠ n in atTop, dist w z ≤ radii n)
    {M : Set (Space d)} :
    ∀ᶠ n in atTop,
      (q.1 ∩ (closedBall w (radii n) ∩ M)).ncard = if z ∈ M then 1 else 0 := by
  obtain ⟨ε, hε, hiso⟩ := exists_isolating_first_radius q.2 w hz hmin hinj
  filter_upwards [hge, hr.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))] with n hn hnε
  have heq : q.1 ∩ closedBall w (radii n) = {z} := by
    apply le_antisymm
    · exact (inter_subset_inter_right _ (closedBall_subset_closedBall hnε.le)).trans hiso.le
    · intro y hy
      subst y
      exact ⟨hz, by simpa [dist_comm] using hn⟩
  rw [← inter_assoc, heq]
  by_cases hzM : z ∈ M
  · simp [hzM]
  · simp [hzM]

end Capacity
