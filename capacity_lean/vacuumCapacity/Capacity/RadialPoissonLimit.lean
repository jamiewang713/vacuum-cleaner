import Capacity.RadialPoissonReveal
import Mathlib.Analysis.SpecificLimits.Basic

/-! The radial mesh converges to the actual first point. The volume may have
an arbitrary Borel mark; continuity of the mark is not required. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal Topology Classical
namespace Capacity

def firstRevealRadius {d : ℕ} (K : Set (Space d)) (hK : MeasurableSet K)
    (w : Space d) (mesh : ℕ) (q : Configuration d) : ℝ :=
  (firstRadialReveal K hK w mesh q : ℝ) / (mesh + 1)

theorem firstRevealRadius_bounds {d : ℕ} (K : Set (Space d)) (hK : MeasurableSet K)
    (w : Space d) (mesh : ℕ) (q : Configuration d) {z : Space d}
    (hz : z ∈ q.1 \ K) (hmin : ∀ y ∈ q.1 \ K, dist w z ≤ dist w y)
    (hcap : dist w z ≤ (mesh : ℝ) + 1) :
    dist w z ≤ firstRevealRadius K hK w mesh q ∧
      firstRevealRadius K hK w mesh q ≤ dist w z + 1 / ((mesh : ℝ) + 1) := by
  let j := ⌈((mesh : ℝ) + 1) * dist w z⌉₊
  have ha : 0 < (mesh : ℝ) + 1 := by positivity
  have hjN : j ≤ (mesh + 1) ^ 2 := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith
  have hzball : z ∈ (radialRevealWindow K hK w mesh j).1 := by
    refine ⟨?_, hz.2⟩
    change dist z w ≤ (j : ℝ) / ((mesh : ℝ) + 1)
    rw [dist_comm, le_div_iff₀ ha]
    simpa only [mul_comm] using (Nat.le_ceil (((mesh : ℝ) + 1) * dist w z))
  have hj : 1 ≤ configurationCount (radialRevealWindow K hK w mesh j) q := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact (Set.ncard_pos (configuration_window_finite q _)).mpr ⟨z, hz.1, hzball⟩ |>.ne'
  have hσj : firstRadialReveal K hK w mesh q ≤ j :=
    hittingBtwn_le_of_mem (Nat.zero_le j) hjN hj
  have hhit : 1 ≤ configurationCount (radialRevealWindow K hK w mesh
      (firstRadialReveal K hK w mesh q)) q := by
    apply hittingBtwn_mem_set (u := fun j (q : Configuration d) =>
      configurationCount (radialRevealWindow K hK w mesh j) q) (s := Ici 1)
    exact ⟨j, ⟨Nat.zero_le j, hjN⟩, hj⟩
  obtain ⟨y, hyq, hyball, hyK⟩ := (Set.ncard_pos (configuration_window_finite q _)).mp hhit
  constructor
  · have hybound : dist w y ≤ firstRevealRadius K hK w mesh q := by
      simpa only [mem_closedBall, dist_comm, firstRevealRadius] using hyball
    exact (hmin y ⟨hyq, hyK⟩).trans hybound
  · have hjceil : (j : ℝ) < ((mesh : ℝ) + 1) * dist w z + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg ha.le dist_nonneg)
    have hσcast : (firstRadialReveal K hK w mesh q : ℝ) ≤ j := by exact_mod_cast hσj
    unfold firstRevealRadius
    apply (div_le_iff₀ ha).mpr
    have hone : 1 / ((mesh : ℝ) + 1) * ((mesh : ℝ) + 1) = 1 := div_mul_cancel₀ 1 ha.ne'
    nlinarith

theorem firstRevealRadius_tendsto {d : ℕ} (K : Set (Space d)) (hK : MeasurableSet K)
    (w : Space d) (q : Configuration d) {z : Space d}
    (hz : z ∈ q.1 \ K) (hmin : ∀ y ∈ q.1 \ K, dist w z ≤ dist w y) :
    Tendsto (fun mesh => firstRevealRadius K hK w mesh q) atTop (𝓝 (dist w z)) ∧
      ∀ᶠ mesh in atTop, dist w z ≤ firstRevealRadius K hK w mesh q := by
  have hcap : ∀ᶠ mesh : ℕ in atTop, dist w z ≤ (mesh : ℝ) + 1 := by
    filter_upwards [eventually_ge_atTop ⌈dist w z⌉₊] with mesh hm
    have hmR : (⌈dist w z⌉₊ : ℝ) ≤ mesh := by exact_mod_cast hm
    linarith [Nat.le_ceil (dist w z)]
  have hb := hcap.mono (fun mesh hm => firstRevealRadius_bounds K hK w mesh q hz hmin hm)
  refine ⟨?_, hb.mono (fun _ h => h.1)⟩
  have hu : Tendsto (fun mesh : ℕ => dist w z + 1 / ((mesh : ℝ) + 1)) atTop (𝓝 (dist w z)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))

def firstPointMarkedTilt {d : ℕ} (K M : Set (Space d)) (w z : Space d) : ℝ :=
  Real.exp ((volume ((ball w (dist w z) \ K) ∩ M)).toReal / 2) *
    (if z ∈ M then (1 / 2 : ℝ) else 1)

theorem firstRadialReveal_tilt_tendsto {d : ℕ} (hd : 0 < d)
    (K : Set (Space d)) (hK : MeasurableSet K) (w : Space d) (q : Configuration d)
    {z : Space d} (hz : z ∈ q.1 \ K) (hmin : ∀ y ∈ q.1 \ K, dist w z ≤ dist w y)
    (hinj : Set.InjOn (dist w) q.1) {M : Set (Space d)} (hM : MeasurableSet M) :
    Tendsto (fun mesh => windowTilt (windowIntersection M hM
      (radialRevealWindow K hK w mesh (firstRadialReveal K hK w mesh q))) q)
      atTop (𝓝 (firstPointMarkedTilt K M w z)) := by
  let radii := fun mesh => firstRevealRadius K hK w mesh q
  have hr := firstRevealRadius_tendsto K hK w q hz hmin
  have hv := tendsto_marked_closedBall_volume hd w (hK.compl.inter hM) hr.1
  have hset (r : ℝ) : (closedBall w r \ K) ∩ M = closedBall w r ∩ (Kᶜ ∩ M) := by
    ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto
  have hset' : (ball w (dist w z) \ K) ∩ M = ball w (dist w z) ∩ (Kᶜ ∩ M) := by
    ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto
  have hfinite : volume (ball w (dist w z) ∩ (Kᶜ ∩ M)) ≠ ∞ :=
    (isBounded_ball.subset inter_subset_left).measure_lt_top.ne
  have hvolR := (ENNReal.tendsto_toReal hfinite).comp hv
  let q' := restrictConfiguration Kᶜ q
  have hcount := marked_count_eventually_first_point q' w hz hmin
    (hinj.mono inter_subset_left) hr.1 hr.2 (M := M)
  have heq (mesh : ℕ) : configurationCount (windowIntersection M hM
      (radialRevealWindow K hK w mesh (firstRadialReveal K hK w mesh q))) q =
      (q'.1 ∩ (closedBall w (radii mesh) ∩ M)).ncard := by
    unfold configurationCount
    congr 1
    ext x
    simp only [windowIntersection, radialRevealWindow, firstRevealRadius, q', radii,
      restrictConfiguration, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  have ht : Tendsto (fun mesh => (1 / 2 : ℝ) ^ configurationCount (windowIntersection M hM
      (radialRevealWindow K hK w mesh (firstRadialReveal K hK w mesh q))) q)
      atTop (𝓝 (if z ∈ M then (1 / 2 : ℝ) else 1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hcount] with mesh hm
    rw [heq, hm]
    split_ifs <;> simp
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hvolR.div_const 2)
  have hh := hexp.mul ht
  simpa only [firstPointMarkedTilt, hset', windowTilt, windowIntersection,
    radialRevealWindow, firstRevealRadius, hset, Function.comp_def] using hh

end Capacity
