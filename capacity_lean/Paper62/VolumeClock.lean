import Capacity.MeasurableRadialCap

/-! The exponential exploration clock of Section 1. All probabilities come
from the original unit Poisson count law. -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Capacity.Paper62

/-- Physical volume exposed by the search from the tip, if its landing is `z`. -/
def queryVolume {d : ℕ} (n : ℕ) (v : Path d) (z : Space d) : ℝ :=
  freshJumpVolume n (dist (v n) z) v

theorem measurable_queryVolume {d : ℕ} (n : ℕ) :
    Measurable (fun p : Path d × Space d => queryVolume n p.1 p.2) := by
  let tip : (Path d × Space d) × Space d → Space d := fun p => p.1.1 n
  have hm : Measurable tip := (measurable_pi_apply n).comp (measurable_fst.comp measurable_fst)
  have hb := measurableSet_lt (measurable_snd.dist hm) (hm.dist (measurable_snd.comp measurable_fst))
  have hh : MeasurableSet {p : (Path d × Space d) × Space d | p.2 ∈ closure (pathHistory p.1.1 n)} := by
    have hmemb : MeasurableSet {p : Path d × Space d | p.2 ∈ closure (pathHistory p.1 n)} := by
      simpa only [mem_closure_iff_infEDist_zero] using
        measurableSet_eq_fun (continuous_infEDist_pathHistory n).measurable
          (measurable_const (a := (0 : ℝ≥0∞)))
    exact hmemb.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_measure_prodMk_left (hb.diff hh)).ennreal_toReal

private theorem fixedPrefix_volume_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (n : ℕ) (v : Path d) {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ queryVolume n v (prefixNextPoint n (v, config ω))} =
      ENNReal.ofReal (Real.exp (-t)) := by
  let K := closure (pathHistory v n)
  let x := v n
  let f (r : ℝ) := volume.real (ball x r \ K)
  have hb : Bornology.IsBounded K := (pathHistory_bounded v n).closure
  have hx : x ∈ K := subset_closure (pathHistory_current_mem v n)
  have hcont : Continuous f := continuous_marked_ball_volume_toReal hd x isClosed_closure.measurableSet.compl
  have hmono : Monotone f := fun _ _ hab =>
    ENNReal.toReal_mono (isBounded_ball.subset sdiff_subset).measure_lt_top.ne
      (measure_mono (sdiff_subset_sdiff_left (ball_subset_ball hab)))
  have hinf : volume Kᶜ = ∞ := by
    rw [compl_eq_univ_sdiff]
    exact measure_sdiff_eq_top (space_volume_univ hd) hb.measure_lt_top.ne
  obtain ⟨E, hE, hv⟩ := exists_window_of_infinite_volume isClosed_closure.measurableSet.compl hinf t
  obtain ⟨s, hs⟩ := E.2.2.subset_closedBall x
  obtain ⟨m, hm⟩ := exists_nat_gt s
  have reach : radialLevelReachable f t := ⟨ht, m, hv.trans (ENNReal.toReal_mono
    (isBounded_ball.subset sdiff_subset).measure_lt_top.ne
    (measure_mono (fun z hz => ⟨closedBall_subset_ball hm (hs hz), hE hz⟩)))⟩
  let r := radialLevelRadius f t
  have hr : f r = t := radialLevelRadius_value hcont (by simp [f, Measure.real]) reach
  let window := freshBallWindow K isClosed_closure.measurableSet x r
  have hvoid := hProcess.void_probability window
  change μ {ω | Disjoint (config ω).1 (ball x r \ K)} =
    ENNReal.ofReal (Real.exp (-(f r))) at hvoid
  rw [hr] at hvoid
  refine (measure_congr ?_).trans hvoid
  filter_upwards [hProcess.ae_infinite hd] with ω hω
  apply propext
  let S := (config ω).1
  have hlocal : LocallyFiniteConfiguration (S \ K) := (config ω).2.mono sdiff_subset
  have hchosen : prefixNextPoint n (v, config ω) = nearestUnvisited (S \ K) x {x} := rfl
  change t ≤ f (dist x (prefixNextPoint n (v, config ω))) ↔ Disjoint S (ball x r \ K)
  have hrad (z : Space d) : t ≤ f (dist x z) ↔ r ≤ dist x z := by
    rw [radialLevelRadius_le_iff hcont hmono reach, and_iff_right dist_nonneg]
  rw [hrad, hchosen,
    nearestUnvisited_radius_iff_void hlocal ((config ω).2.infinite_sdiff_bounded hω hb)]
  constructor
  · intro h
    apply Set.disjoint_left.mpr
    rintro z hz ⟨hball, hK⟩
    exact Set.disjoint_left.mp h ⟨hz, hK⟩ ⟨hball, fun hit =>
      hK ((show z = x by simpa using hit).symm ▸ hx)⟩
  · intro h
    apply Set.disjoint_left.mpr
    rintro z ⟨hz, hK⟩ ⟨hball, _⟩
    exact Set.disjoint_left.mp h hz ⟨hball, hK⟩

/-- The increment at the next query has the mean-one exponential tail
even after testing any measurable event in the completed path prefix. -/
private theorem queryVolume_tail_of_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (start : Space d) (n : ℕ)
    {P : Set (Path d)} (hP : MeasurableSet P)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | greedyPrefix start n (config ω) ∈ P ∧
      t ≤ queryVolume n (greedyPrefix start n (config ω)) (greedyPath (config ω).1 start (n+1))} =
      ENNReal.ofReal (Real.exp (-t)) * μ {ω | greedyPrefix start n (config ω) ∈ P} := by
  let := hProcess.isProbabilityMeasure
  let v (ω : Ω) := greedyPrefix start n (config ω)
  let z (ω : Ω) := greedyPath (config ω).1 start (n + 1)
  have hv : Measurable v := (measurable_greedyPrefix start n).comp hc
  have hz : Measurable z := measurable_greedyPath_eval hc measurable_const (n + 1)
  let A : Set (Path d × Space d) := {p | p.1 ∈ P ∧ t ≤ queryVolume n p.1 p.2}
  have hA : MeasurableSet A := (hP.preimage measurable_fst).inter
    (measurableSet_le measurable_const (measurable_queryVolume n))
  let Y (p : Ω × Ω) := (v p.1, prefixNextPoint n (v p.1, config p.2))
  have hY : Measurable Y := (hv.comp measurable_fst).prodMk ((measurable_prefixNextPoint n).comp
    ((hv.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  change μ ((fun ω => (v ω, z ω)) ⁻¹' A) = _ * μ (v ⁻¹' P)
  rw [← Measure.map_apply (hv.prodMk hz) hA, hProcess.next_point_joint_law_of_measurable hc hd start n]
  change ((μ.prod μ).map Y) A = _
  rw [Measure.map_apply hY hA, Measure.prod_apply (hA.preimage hY)]
  refine (lintegral_congr (g := (v ⁻¹' P).indicator (fun _ => ENNReal.ofReal (Real.exp (-t)))) ?_).trans
    (lintegral_indicator_const (hP.preimage hv) _)
  intro ω
  by_cases hω : v ω ∈ P
  · rw [indicator_of_mem (show ω ∈ v ⁻¹' P from hω)]
    change μ {η | v ω ∈ P ∧ t ≤ queryVolume n (v ω) (prefixNextPoint n (v ω, config η))} = _
    simpa only [hω, true_and] using fixedPrefix_volume_tail hProcess hd n (v ω) ht
  · simp [A, Y, hω]

/-- Joint survival against an arbitrary measurable prefix test, under the original count law. -/
theorem queryVolume_tail_on_prefix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (n : ℕ) {P : Set (Path d)} (hP : MeasurableSet P)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | greedyPrefix start n (config ω) ∈ P ∧
      t ≤ queryVolume n (greedyPrefix start n (config ω)) (greedyPath (config ω).1 start (n+1))} =
      ENNReal.ofReal (Real.exp (-t)) * μ {ω | greedyPrefix start n (config ω) ∈ P} :=
  queryVolume_tail_of_measurable hProcess.completion hProcess.configuration_measurable_completion
    hd start n hP ht

/-- Increment with index `i` is exposed on the step from `i` to `i+1`. -/
def volumeIncrement {d : ℕ} (i : ℕ) (v : Path d) : ℝ := queryVolume i v (v (i + 1))

theorem measurable_volumeIncrement {d : ℕ} (i : ℕ) : Measurable (volumeIncrement (d := d) i) := by
  have hp : Measurable (fun v : Path d => (v, v (i+1))) :=
    measurable_id.prodMk (measurable_pi_apply (i+1))
  change Measurable ((fun p : Path d × Space d => queryVolume i p.1 p.2) ∘
    (fun v : Path d => (v, v (i+1))))
  exact (measurable_queryVolume i).comp hp

theorem volumeIncrement_eq {d : ℕ} (hd : 0 < d) (S : Set (Space d)) (start : Space d) (i : ℕ) :
    volumeIncrement i (greedyPath S start) = volume.real (stepBall S start i \ sweptHistory S start i) := by
  unfold volumeIncrement queryVolume freshJumpVolume Measure.real
  congr 1
  apply measure_congr
  filter_upwards [closure_pathHistory_ae_eq hd (greedyPath S start) i] with z hz
  change (z ∈ _ ∧ z ∉ closure (pathHistory _ i)) = (z ∈ _ ∧ z ∉ sweptHistory S start i)
  rw [← pathHistory_greedyPath, show (z ∈ closure (pathHistory _ i)) = (z ∈ pathHistory _ i) from hz]
  rfl

private theorem queryVolume_freeze {d : ℕ} (v : Path d) {i n : ℕ} (hi : i ≤ n) (z : Space d) :
    queryVolume i (freezePath n v) z = queryVolume i v z := by
  have hh : pathHistory (freezePath n v) i = pathHistory v i :=
    pathHistory_congr (fun k hk => congrArg v (min_eq_left (hk.trans hi)))
  simp only [queryVolume, freshJumpVolume, hh, freezePath, min_eq_left hi]

/-- All finite joint survival functions factor into the mean-one exponential
tails. The thresholds can be chosen separately for every query. -/
theorem volumeIncrement_joint_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (n : ℕ) :
    μ {ω | ∀ i < n, t i ≤ volumeIncrement i (greedyPath (config ω).1 start)} =
      ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-t i)) := by
  let := hProcess.isProbabilityMeasure
  induction n with
  | zero => simp
  | succ n ih =>
    let P : Set (Path d) := {v | ∀ i < n, t i ≤ volumeIncrement i v}
    have hP : MeasurableSet P := by
      simp only [P, Set.ofPred_forall]
      apply MeasurableSet.iInter (fun i => ?_)
      apply MeasurableSet.iInter (fun _ => ?_)
      exact measurableSet_le (measurable_const (a := t i)) (measurable_volumeIncrement (d := d) i)
    have hprefix (v : Path d) : freezePath n v ∈ P ↔ v ∈ P := by
      change (∀ i < n, _ ≤ _) ↔ ∀ i < n, _ ≤ _
      apply forall_congr' (fun i => forall_congr' (fun hi => ?_))
      simp only [volumeIncrement, queryVolume_freeze v hi.le, freezePath,
        min_eq_left (Nat.succ_le_of_lt hi)]
    have h := queryVolume_tail_on_prefix hProcess hd start n hP (ht n)
    have hsplit (v : Path d) : (∀ i < n + 1, t i ≤ volumeIncrement i v) ↔
        freezePath n v ∈ P ∧ t n ≤ queryVolume n (freezePath n v) (v (n+1)) := by
      rw [hprefix, queryVolume_freeze v le_rfl]
      exact Nat.forall_lt_succ_right
    rw [Finset.prod_range_succ, mul_comm, ← ih]
    refine (congrArg μ (Set.ext (fun ω => hsplit (greedyPath (config ω).1 start)))).trans ?_
    refine h.trans (congrArg (fun B : Set Ω => ENNReal.ofReal (Real.exp (-t n)) * μ B) ?_)
    exact Set.ext (fun ω => hprefix (greedyPath (config ω).1 start))

end Capacity.Paper62
