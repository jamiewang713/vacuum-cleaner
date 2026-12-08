import Capacity.DemonRegionalVolume

/-! The accumulated regional fresh-volume clock is exactly the volume of
the actual swept history in the region, including exterior-centered balls. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity
namespace Demon

theorem closure_history_ae_eq {d : ℕ} (hd : 0 < d) (r : Record d) (n : ℕ) :
    closure (history r n) =ᵐ[volume] history r n := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  induction n with
  | zero => simp only [history, closure_singleton]; rfl
  | succ n ih =>
    have hb : closure (ball (r.1 n) (dist (r.1 n) (r.2 (n + 1)))) =ᵐ[volume]
        ball (r.1 n) (dist (r.1 n) (r.2 (n + 1))) :=
      closure_ae_eq_of_null_frontier
        (measure_mono_null frontier_ball_subset_sphere (Measure.addHaar_sphere volume _ _))
    simp only [history, closure_union, closure_singleton]
    filter_upwards [ih, hb] with z hz hzb
    change (z ∈ closure (history r n) ∪
      ({r.2 (n + 1)} ∪ ({r.1 n} ∪ closure (ball (r.1 n) (dist (r.1 n) (r.2 (n + 1))))))) =
      (z ∈ history r n ∪
      ({r.2 (n + 1)} ∪ ({r.1 n} ∪ ball (r.1 n) (dist (r.1 n) (r.2 (n + 1))))))
    simp only [mem_union]
    rw [show (z ∈ closure (history r n)) = (z ∈ history r n) from hz,
      show (z ∈ closure (ball (r.1 n) (dist (r.1 n) (r.2 (n + 1))))) =
        (z ∈ ball (r.1 n) (dist (r.1 n) (r.2 (n + 1)))) from hzb]

theorem volume_append_search {d : ℕ} (hd : 0 < d) (r : Record d) (n : ℕ)
    (w z : Space d) {M : Set (Space d)} (hM : MeasurableSet M) :
    volume ((history r n ∪ ({z} ∪ ({w} ∪ ball w (dist w z)))) ∩ M) =
      volume (history r n ∩ M) + volume ((ball w (dist w z) \ closure (history r n)) ∩ M) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hz : ∀ᵐ y : Space d ∂volume, y ∉ ({z} : Set (Space d)) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton z)
  have hw : ∀ᵐ y : Space d ∂volume, y ∉ ({w} : Set (Space d)) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton w)
  have he : (((history r n ∪ ({z} ∪ ({w} ∪ ball w (dist w z)))) ∩ M) : Set (Space d)) =ᵐ[volume]
      ((history r n ∩ M) ∪ ((ball w (dist w z) \ closure (history r n)) ∩ M) : Set (Space d)) := by
    filter_upwards [closure_history_ae_eq hd r n, hz, hw] with y hy hyz hyw
    apply propext
    change ((y ∈ history r n ∨ y ∈ ({z} : Set (Space d)) ∨
      y ∈ ({w} : Set (Space d)) ∨ y ∈ ball w (dist w z)) ∧ y ∈ M) ↔
      (y ∈ history r n ∧ y ∈ M) ∨
        ((y ∈ ball w (dist w z) ∧ y ∉ closure (history r n)) ∧ y ∈ M)
    simp only [hyz, hyw, false_or]
    rw [show (y ∈ closure (history r n)) = (y ∈ history r n) from hy]
    tauto
  rw [measure_congr he, measure_union]
  · apply Set.disjoint_left.mpr
    rintro y ⟨hy, _⟩ ⟨⟨_, hn⟩, _⟩
    exact hn (subset_closure hy)
  · exact (isOpen_ball.measurableSet.diff isClosed_closure.measurableSet).inter hM

theorem accumulatedRegionalVolume_eq_swept_volume {d : ℕ} (hd : 0 < d)
    {Ω E : Type*} [MeasurableSpace E] {D : Set (Space d)}
    (config : Ω → Configuration d) (π : Policy d D E) (start : Space d)
    {M : Set (Space d)} (hM : MeasurableSet M) (N : ℕ) (p : E × Ω) :
    accumulatedRegionalVolume config π start M N p =
      (volume (swept (config p.2).1 π p.1 start N ∩ M)).toReal := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  induction N with
  | zero =>
    have hz : volume (({start} : Set (Space d)) ∩ M) = 0 :=
      measure_mono_null inter_subset_left (measure_singleton start)
    simpa only [accumulatedRegionalVolume, swept, record, history, hz, ENNReal.toReal_zero]
  | succ n ih =>
    let r := record (config p.2).1 π p.1 start n
    let w := center π n p.1 r
    let z := path (config p.2).1 π p.1 start (n + 1)
    have he := volume_append_search hd r n w z hM
    have hfinite₁ : volume (history r n ∩ M) ≠ ∞ :=
      ((history_bounded r n).subset inter_subset_left).measure_lt_top.ne
    have hfinite₂ : volume ((ball w (dist w z) \ closure (history r n)) ∩ M) ≠ ∞ :=
      (isBounded_ball.subset (inter_subset_left.trans sdiff_subset)).measure_lt_top.ne
    rw [accumulatedRegionalVolume, ih, swept_succ]
    change (volume (history r n ∩ M)).toReal +
      regionalFreshVolume π M n (observation config π start n p) z =
        (volume ((history r n ∪ ({z} ∪ ({w} ∪ ball w (dist w z)))) ∩ M)).toReal
    rw [he, ENNReal.toReal_add hfinite₁ hfinite₂]
    congr 1
    unfold regionalFreshVolume
    simp only [observation, observedRecord, center_observed, history_observed]
    rfl

end Demon

/-- The all-time volume-to-discovery inequality for the full swept set. -/
theorem UnitPoissonCountLaw.demon_swept_volume_excess_tail
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) {M : Set (Space d)} (hM : MeasurableSet M) (u : ℝ) :
    (ν.prod μ) {p | ∃ N : ℕ,
      2 * Real.log 2 * Demon.regionalDiscoveryCount config π start M N p + 2 * u ≤
        (volume (Demon.swept (config p.2).1 π p.1 start N ∩ M)).toReal} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  simpa only [Demon.accumulatedRegionalVolume_eq_swept_volume hd config π start hM] using
    hProcess.demon_regional_volume_excess_tail hc hd ν π hD start hM u

/-- Reaching regional volume A requires at least A/(4 log 2) discoveries,
outside one exceptional event of probability exp(-A/4). -/
theorem UnitPoissonCountLaw.demon_swept_volume_few_discoveries_tail
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) {M : Set (Space d)} (hM : MeasurableSet M) (A : ℝ) :
    (ν.prod μ) {p | ∃ N : ℕ,
      A ≤ (volume (Demon.swept (config p.2).1 π p.1 start N ∩ M)).toReal ∧
        4 * Real.log 2 * Demon.regionalDiscoveryCount config π start M N p ≤ A} ≤
      ENNReal.ofReal (Real.exp (-(A / 4))) := by
  apply (measure_mono ?_).trans
    (hProcess.demon_swept_volume_excess_tail hc hd ν π hD start hM (A / 4))
  rintro p ⟨N, hV, hK⟩
  exact ⟨N, by linarith⟩

end Capacity
