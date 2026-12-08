import Capacity.BrownianRestart
import Mathlib.Probability.Process.HittingTime

/-! The capped interval exit in the Brownian strip argument is a stopping
time. This discharges the stopping-time premise when the proved Brownian
restart theorem is applied to this concrete exit. The deterministic boundary
facts here are used in `BrownianExitMoments.lean` to prove the short-time
upper-exit probability and the mean capped exit-time bound. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace Capacity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A continuous path on a compact, separable index space reaches a closed
threshold on a measurable event. This also works in the raw past sigma algebra. -/
theorem measurable_exists_ge_compact
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [SecondCountableTopology K] [Nonempty K]
    (Y : K → Ω → ℝ) (hcont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hmeas : ∀ t, Measurable (Y t)) (a : ℝ) :
    MeasurableSet {ω | ∃ t, a ≤ Y t ω} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  have : Countable D := hDc.to_subtype
  have heq : {ω | ∃ t, a ≤ Y t ω} =
      ⋂ n : ℕ, ⋃ t : D, {ω | a - 1 / ((n : ℝ) + 1) < Y t ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩ n
      obtain ⟨s, hsD, hs⟩ := hDd.exists_mem_open
        (isOpen_lt continuous_const (hcont ω))
        (show {s | a - 1 / ((n : ℝ) + 1) < Y s ω}.Nonempty from
          ⟨t, by
            change a - 1 / ((n : ℝ) + 1) < Y t ω
            have : (0 : ℝ) < 1 / (n + 1) := by positivity
            linarith⟩)
      exact ⟨⟨s, hsD⟩, hs⟩
    · intro h
      obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hcont ω).continuousOn
      refine ⟨t, ?_⟩
      by_contra hlt
      have hpos : 0 < a - Y t ω := sub_pos.mpr (lt_of_not_ge hlt)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      obtain ⟨s, hs⟩ := h n
      have hm : Y s ω ≤ Y t ω := ht (mem_univ (s : K))
      linarith
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun t ↦
    measurableSet_lt measurable_const (hmeas t)

/-- Exit from `(0,b)`, capped at `T`. The definition uses the actual
continuous path, rather than an assumed stopping-time witness. -/
def brownianIntervalExit (B : ℝ≥0 → Ω → ℝ) (x b : ℝ) (T : ℝ≥0) : Ω → ℝ≥0 :=
  hittingBtwn (fun t ω ↦ x + B t ω) (Ioo 0 b)ᶜ 0 T

omit mΩ in
theorem brownianIntervalExit_le (x b : ℝ) (T : ℝ≥0) (ω : Ω) :
    brownianIntervalExit B x b T ω ≤ T := hittingBtwn_le ω

omit mΩ in
/-- Indistinguishable paths have the same concrete capped exit. -/
theorem brownianIntervalExit_congr {C : ℝ≥0 → Ω → ℝ}
    (x b : ℝ) (T : ℝ≥0) (ω : Ω) (heq : ∀ t, B t ω = C t ω) :
    brownianIntervalExit B x b T ω = brownianIntervalExit C x b T ω := by
  let H (f : ℝ≥0 → ℝ) : ℝ≥0 :=
    hittingBtwn (fun t (_ : Unit) ↦ f t) (Ioo 0 b)ᶜ 0 T ()
  change H (fun t ↦ x + B t ω) = H (fun t ↦ x + C t ω)
  exact congrArg H (funext fun t ↦ congrArg (x + ·) (heq t))

omit mΩ in
/-- For a continuous path, the capped exit is at most `t<T` exactly when
the path has left the interval by `t`. Closedness makes the infimum an
attained hitting time. -/
theorem brownianIntervalExit_le_iff
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω))
    (x b : ℝ) {T t : ℝ≥0} (ht : t < T) (ω : Ω) :
    brownianIntervalExit B x b T ω ≤ t ↔
      ∃ s ∈ Icc 0 t, x + B s ω ∉ Ioo 0 b := by
  constructor
  · intro h
    have hex : ∃ s ∈ Icc (0 : ℝ≥0) T, x + B s ω ∈ (Ioo 0 b)ᶜ := by
      by_contra hn
      have heq : brownianIntervalExit B x b T ω = T := by
        simp only [brownianIntervalExit, hittingBtwn, if_neg hn]
      rw [heq] at h
      exact (not_le_of_gt ht) h
    let S := Icc (0 : ℝ≥0) T ∩ {s | x + B s ω ∈ (Ioo 0 b)ᶜ}
    have hSclosed : IsClosed S :=
      isClosed_Icc.inter (isOpen_Ioo.isClosed_compl.preimage (continuous_const.add (hcont ω)))
    have hSne : S.Nonempty := by obtain ⟨s, hs, hmem⟩ := hex; exact ⟨s, hs, hmem⟩
    have hin := hSclosed.csInf_mem hSne (OrderBot.bddBelow S)
    have heq : brownianIntervalExit B x b T ω = sInf S := by
      simp only [brownianIntervalExit, hittingBtwn, if_pos hex, S]
    rw [heq] at h
    exact ⟨sInf S, ⟨zero_le, h⟩, hin.2⟩
  · rintro ⟨s, hs, hmem⟩
    exact (hittingBtwn_le_of_mem hs.1 (hs.2.trans ht.le) hmem).trans hs.2

omit mΩ in
/-- The raw Brownian past knows whether the capped interval exit has
occurred. No right-continuous or completed filtration is assumed. -/
theorem brownianIntervalExit_stopping
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (x b : ℝ) (T t : ℝ≥0) :
    MeasurableSet[brownianPast B t] {ω | brownianIntervalExit B x b T ω ≤ t} := by
  by_cases ht : T ≤ t
  · have heq : {ω | brownianIntervalExit B x b T ω ≤ t} = univ :=
      Set.eq_univ_of_forall fun ω ↦ (brownianIntervalExit_le x b T ω).trans ht
    rw [heq]
    exact MeasurableSet.univ
  · have ht' : t < T := lt_of_not_ge ht
    have hBm (s : Icc (0 : ℝ≥0) t) :
        @Measurable Ω ℝ (brownianPast B t) _ (B s) := by
      have hp : @Measurable Ω (Iic t → ℝ) (brownianPast B t) _
          (fun ω s ↦ B s ω) := comap_measurable _
      exact (measurable_pi_apply (⟨s, s.2.2⟩ : Iic t)).comp hp
    let : Nonempty (Icc (0 : ℝ≥0) t) := ⟨⟨0, zero_le, zero_le⟩⟩
    have hl := @measurable_exists_ge_compact Ω (brownianPast B t)
      (Icc (0 : ℝ≥0) t) _ _ _ _
      (fun s ω ↦ -(x + B s ω))
      (fun ω ↦ (continuous_const.add ((hcont ω).comp continuous_subtype_val)).neg)
      (fun s ↦ (measurable_const.add (hBm s)).neg) 0
    have hr := @measurable_exists_ge_compact Ω (brownianPast B t)
      (Icc (0 : ℝ≥0) t) _ _ _ _
      (fun s ω ↦ x + B s ω)
      (fun ω ↦ continuous_const.add ((hcont ω).comp continuous_subtype_val))
      (fun s ↦ measurable_const.add (hBm s)) b
    convert hl.union hr using 1
    ext ω
    rw [Set.mem_ofPred_eq, brownianIntervalExit_le_iff hcont x b ht']
    simp only [mem_Ioo, not_and_or, not_lt, mem_union, mem_ofPred_eq,
      neg_nonneg, Subtype.exists, exists_prop]
    aesop

omit mΩ in
/-- A continuous path started in the interval is still in its closure at
the capped exit. This includes a cap reached before any actual exit. -/
theorem brownianIntervalExit_terminal_mem_Icc
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (x b : ℝ) (T : ℝ≥0) (ω : Ω)
    (hstart : x + B 0 ω ∈ Ioo 0 b) :
    x + B (brownianIntervalExit B x b T ω) ω ∈ Icc 0 b := by
  let τ := brownianIntervalExit B x b T ω
  by_cases hzero : τ = 0
  · change x + B τ ω ∈ Icc 0 b
    rw [hzero]
    exact ⟨hstart.1.le, hstart.2.le⟩
  · have hpos : 0 < τ := pos_of_ne_zero hzero
    have hmap : MapsTo (fun t ↦ x + B t ω) (Iio τ) (Icc 0 b) := by
      intro s hs
      have hin : x + B s ω ∈ Ioo 0 b := by
        have hn := notMem_of_lt_hittingBtwn (n := (0 : ℝ≥0)) (m := T) (ω := ω)
          (u := fun t ω ↦ x + B t ω) (s := (Ioo 0 b)ᶜ) hs (zero_le : (0 : ℝ≥0) ≤ s)
        exact not_not.mp hn
      exact ⟨hin.1.le, hin.2.le⟩
    apply hmap.closure_left (continuous_const.add (hcont ω)) isClosed_Icc
    rw [closure_Iio' (show (Iio τ).Nonempty from ⟨0, hpos⟩)]
    change τ ≤ τ
    exact le_rfl

omit mΩ in
/-- If the cap has not been reached, the continuous exit lands on exactly
one of the two boundary points; it cannot overshoot the interval. -/
theorem brownianIntervalExit_terminal_boundary
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (x b : ℝ) (T : ℝ≥0) (ω : Ω)
    (hstart : x + B 0 ω ∈ Ioo 0 b)
    (hlt : brownianIntervalExit B x b T ω < T) :
    x + B (brownianIntervalExit B x b T ω) ω = 0 ∨
      x + B (brownianIntervalExit B x b T ω) ω = b := by
  let τ := brownianIntervalExit B x b T ω
  have hclosed := brownianIntervalExit_terminal_mem_Icc hcont x b T ω hstart
  obtain ⟨s, hs, hout⟩ := (brownianIntervalExit_le_iff hcont x b hlt ω).mp le_rfl
  have heq : s = τ := le_antisymm hs.2
    (hittingBtwn_le_of_mem hs.1 (hs.2.trans hlt.le) hout)
  rw [heq] at hout
  change x + B τ ω ∉ Ioo 0 b at hout
  change x + B τ ω ∈ Icc 0 b at hclosed
  rcases not_and_or.mp hout with h | h
  · exact Or.inl (le_antisymm (le_of_not_gt h) hclosed.1)
  · exact Or.inr (le_antisymm hclosed.2 (le_of_not_gt h))

/-- Restart at the concrete capped interval exit. The usual continuous,
coordinate-measurable Brownian version has a fresh Brownian future here. -/
theorem brownian_restart_at_intervalExit
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (x b : ℝ) (T : ℝ≥0) :
    IsBrownianReal (fun s ω ↦
      B (brownianIntervalExit B x b T ω + s) ω -
      B (brownianIntervalExit B x b T ω) ω) P :=
  brownian_restart_isBrownian hB
    (measurable_uncurry_of_continuous_of_measurable hcont hBm)
    _ (brownianIntervalExit_stopping hcont x b T)

/-- The same fresh-law conclusion for the original Brownian version,
requiring continuity only almost surely. The exceptional-path modification
is constructed and is indistinguishable from the original process. -/
theorem brownian_restart_at_intervalExit_ae
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (x b : ℝ) (T : ℝ≥0) :
    IsBrownianReal (fun s ω ↦
      B (brownianIntervalExit B x b T ω + s) ω -
      B (brownianIntervalExit B x b T ω) ω) P := by
  obtain ⟨C, hC, hCm, hCc, heq⟩ := brownian_continuous_version hB hBm
  have hr := brownian_restart_at_intervalExit hC hCm hCc x b T
  have he : ∀ᵐ ω ∂P, ∀ s,
      C (brownianIntervalExit C x b T ω + s) ω - C (brownianIntervalExit C x b T ω) ω =
      B (brownianIntervalExit B x b T ω + s) ω - B (brownianIntervalExit B x b T ω) ω := by
    filter_upwards [heq] with ω hω s
    have hexit : brownianIntervalExit C x b T ω = brownianIntervalExit B x b T ω := by
      dsimp only [brownianIntervalExit, hittingBtwn]
      simp_rw [hω]
      have hex : (∃ j ∈ Icc 0 T, x + C j ω ∈ (Ioo 0 b)ᶜ) ↔
          (∃ j ∈ Icc 0 T, x + B j ω ∈ (Ioo 0 b)ᶜ) := by
        constructor
        · rintro ⟨j, hj, hmem⟩
          exact ⟨j, hj, by simpa only [hω j] using hmem⟩
        · rintro ⟨j, hj, hmem⟩
          exact ⟨j, hj, by simpa only [hω j] using hmem⟩
      rw [hex]
    rw [hexit, hω, hω]
  refine ⟨hr.toIsPreBrownianReal.congr (fun s ↦ he.mono fun ω hω ↦ hω s), ?_⟩
  filter_upwards [hr.cont, he] with ω hcont hω
  exact hcont.congr hω

end Capacity
