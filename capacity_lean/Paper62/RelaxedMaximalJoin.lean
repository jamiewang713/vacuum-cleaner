import Paper62.RelaxedTerminalRecords
import Paper62.FreeRelaxedWindows
import Capacity.DemonStreamPrefix

/-! Maximal joining on the original common stream at the retry threshold on p. 17. -/
noncomputable section
open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Each exceptional event for the pair costs at most one window failure from
each marginal. The marginal events include their terminal window continuations. -/
theorem paired_window_exceptions {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d) (x : Space d) (a T L : ℕ) (hL : 0 < L)
    (b s₀ δ : ℝ) (e : ℝ≥0∞) (window : ∀ w : Space d,
      μ {z | ∃ u ≤ a+T, ¬ freeRelaxationWindow (greedyPath (cfg z).1 w) b s₀ δ u L} ≤ e) :
    let π := Demon.stay (univ : Set (Space d)) Unit
    let P := (Demon.cleanerSavedPairLaw μ cfg univ x a).prod (Measure.infinitePi (fun _ : ℕ => μ))
    P {p | ¬ HasGoodWindows (pairedRelaxedTime cfg a 0 s₀) L T p} ≤ e+e ∧
    P {p | ¬ Demon.pairJumpBound cfg π a π 0 T (4*max s₀ (⌈b^δ⌉₊:ℝ)) p} ≤ e+e := by
  intro π P
  let σ := Demon.cleanerSavedPairLaw μ cfg univ x a
  let : IsProbabilityMeasure σ := Demon.cleanerSavedPairLaw_probability μ hc MeasurableSet.univ x a
  let bad (q : ℕ) (f : Demon.CleanerSavedPair d → Unit × Demon.Record d) : Set (Demon.PairSample d Unit Unit Ω) :=
    {p | (Demon.commonStepRun π q (f p.1) (fun j => cfg (p.2 j)) (T+L)).2 ∈ failedRecordWindows q T L b s₀ δ}
  have second : σ.map Prod.snd = ((Measure.dirac ()).prod μ).map (Demon.observation cfg π 0 0) := by
    calc
      _ = σ.map (fun _ => Demon.initialObservation () (0 : Space d)) :=
        Measure.map_congr (Demon.cleanerSavedPairLaw_snd_ae μ hc MeasurableSet.univ x a)
      _ = _ := by
        have hzero : Demon.observation cfg π 0 0 = fun _ : Unit × Ω => Demon.initialObservation () (0 : Space d) := by
          funext p; rw [Demon.observation_zero]
        rw [hzero]
        simp only [Measure.map_const,measure_univ,one_smul]
  have left : P (bad a Prod.fst) ≤ e := (terminal_record_window_failure hp hc hd σ measurable_fst x a T L b s₀ δ
    (Demon.cleanerSavedPairLaw_fst μ hc MeasurableSet.univ x a)).trans (window x)
  have right : P (bad 0 Prod.snd) ≤ e := by
    apply (terminal_record_window_failure hp hc hd σ measurable_snd 0 0 T L b s₀ δ second).trans
    apply (measure_mono ?_).trans (window 0)
    rintro z ⟨u,le,fail⟩
    exact ⟨u,by omega,fail⟩
  have both := (measure_union_le (bad a Prod.fst) (bad 0 Prod.snd) (μ:=P)).trans (add_le_add left right)
  have good (p : Demon.PairSample d Unit Unit Ω) (outside : p ∉ bad a Prod.fst ∪ bad 0 Prod.snd) :=
    paired_windows_of_terminal cfg a 0 T L hL b s₀ δ p (fun h => outside (Or.inl h)) (fun h => outside (Or.inr h))
  constructor
  · apply (measure_mono ?_).trans both
    intro p failed
    by_contra h; exact failed (good p h).1
  · apply (measure_mono ?_).trans both
    intro p failed
    by_contra h; exact failed (good p h).2

/-- For every nonempty prefix the H1 inputs have strictly smaller indices.
The retry tail is paid once, before the marginal window exceptions. -/
theorem maximal_join_at_retry_scale.{u} {α A h : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hh : 0 < h)
    (gap : 6*h < Real.log 1.02) :
    ∀ᶠ d : ℕ in atTop, ∀ (a T : ℕ), 0 < a → baseHorizon α d < a+T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ (ε δ : ℝ), ε ≤ 1 →
      let n := a+T
      let b := ⌊Real.sqrt n/30⌋₊
      let L := ⌈(b:ℝ)^ε⌉₊
      let s₀ := Real.exp (h*d)
      (∀ j ∈ Finset.Ioc (d^100) (min T (n-1)), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      (Real.exp (2*A*d) ≤ b → 100*b^2 < n →
        ∀ (o : Space d) (π : ProtectedPolicy d (ball o (4*(b:ℝ))) (Configuration d))
        (ν : Measure (Configuration d)) [IsProbabilityMeasure ν],
        (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2) ∈ failedCoreWindow o b s₀ δ L} ≤
          ENNReal.ofReal (Real.exp (-(Real.log b)^2))) →
      ∀ (K : ℕ) (x : Space d), (Measure.infinitePi (fun _ : ℕ => μ))
        ((Demon.streamPrefixPair cfg univ x a) ⁻¹' prefixDiscrepancy a n
          (fun _ => 2*(4*max s₀ (⌈(b:ℝ)^δ⌉₊:ℝ))*(K+1)*(L+1))) ≤
        (1/4)^K + 8*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) := by
  filter_upwards [relaxed_prefix_discrepancy.{u} hh gap, free_windows_of_earlier_h2.{u} hα hA,
    free_window_log_size hα A hA,eventually_ge_atTop 1] with d join windows size hd
  intro a T ha hn Ω _ μ _ cfg hp hc ε δ hε n b L s₀ h₁ h₂ K x
  have base : 1 ≤ (b:ℝ) := (free_window_scales hd hA (size n hn)).1
  have len : 0 < L := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith : 0 < (b:ℝ)) _)
  let e := ENNReal.ofReal (Real.exp (-(Real.log n)^2/20))
  have marg := paired_window_exceptions hp hc hd x a T L len b s₀ δ (2*e)
    (fun w => windows n hn hp hc w s₀ ε δ hε h₂)
  have prior (j : ℕ) (hj : j ∈ Finset.Ioc (d^100) T) := h₁ j (Finset.mem_Ioc.mpr
    ⟨(Finset.mem_Ioc.mp hj).1,by dsimp [n]; have := (Finset.mem_Ioc.mp hj).2; omega⟩)
  rw [← Measure.map_apply (Demon.measurable_streamPrefixPair hc MeasurableSet.univ x a)
    (measurableSet_prefixDiscrepancy a n _), hp.demon_streamPrefixPair_law hc hd MeasurableSet.univ]
  let J := 4*max s₀ (⌈(b:ℝ)^δ⌉₊:ℝ)
  have hJ : 0 ≤ J := mul_nonneg (by norm_num) ((Real.exp_pos _).le.trans (le_max_left _ _))
  apply (join hp hc x a T L K J hJ prior).trans
  apply (add_le_add (add_le_add le_rfl marg.1) marg.2).trans
  change (1/4:ℝ≥0∞)^K + (2*e+2*e) + (2*e+2*e) ≤ (1/4)^K + 8*e
  exact le_of_eq (by ring)

end Capacity.Paper62
