import Capacity.DemonLocalRadialDensity
import Capacity.H2Statement
import Capacity.RegionSpendingClock
import Capacity.DemonLocalization

/-! The proposed nine-tenths window-density H2. The first local volume is exactly 1/100.
The event uses the ordinary search clock and the entire retained history.
Domains and deterministic starting points are quantified separately. An external
random seed is independent of the Poisson configuration, through the product law.
This file defines a hypothesis; it does not assert that the cleaner satisfies it. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

structure H2DensityParameters where
  cutoff : ℕ
  radius : ℝ
  growth : ℝ
  largerVolume : ℝ≥0∞
  exponent : ℝ
  tailConstant : ℝ
  minScale : ℝ

namespace H2DensityParameters

def firstVolume : ℝ≥0∞ := 1 / 100

def window (p : H2DensityParameters) (T : ℝ) : ℕ :=
  ⌈(Real.sqrt T) ^ p.exponent⌉₊

def innerRadius (d : ℕ) (T : ℝ) : ℝ := (1 - 3 / (d : ℝ)) * Real.sqrt T

def count {d : ℕ} (p : H2DensityParameters) (T : ℝ) (r : Demon.Record d)
    (s L : ℕ) : ℕ :=
  Demon.finiteRadiusGeometryCount r 0 p.cutoff (Real.sqrt T / d)
    p.radius p.growth firstVolume p.largerVolume s L

theorem count_mono_window {d : ℕ} (p : H2DensityParameters) (T : ℝ)
    (r : Demon.Record d) (s : ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.count T r s a ≤ p.count T r s b := by
  unfold count Demon.finiteRadiusGeometryCount
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht, hg⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
    ⟨(Finset.mem_Ioc.mp ht).1, (Finset.mem_Ioc.mp ht).2.trans (by omega)⟩, hg⟩

theorem count_observed {d : ℕ} (p : H2DensityParameters) (T : ℝ)
    (r : Demon.Record d) (s L m : ℕ) (hm : s + L ≤ m) :
    p.count T (Demon.observed m r) s L = p.count T r s L := by
  unfold count Demon.finiteRadiusGeometryCount
  congr 1
  apply Finset.filter_congr
  intro t ht
  exact Demon.finiteRadiusHistoryGeometry_congr_observed
    (Demon.observed_nested (by have := (Finset.mem_Ioc.mp ht).2; omega) r)
      p.cutoff (Real.sqrt T / d) p.radius p.growth firstVolume p.largerVolume

theorem measurable_count {d : ℕ} (p : H2DensityParameters) (T : ℝ) (s L : ℕ) :
    Measurable (fun r : Demon.Record d => p.count T r s L) :=
  Demon.measurable_finiteRadiusGeometryCount 0 p.cutoff (Real.sqrt T / d)
    p.radius p.growth firstVolume p.largerVolume s L

end H2DensityParameters

theorem shallowSpendingCount_le_succ {d : ℕ} (R : ℝ) (W : Path d) (n : ℕ) :
    shallowSpendingCount R W n ≤ n + 1 := by
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem le_shallowSpendingTime_iff {d : ℕ} (R : ℝ) (W : Path d) (m : ℕ) :
    (m : ℕ∞) ≤ shallowSpendingTime R W ↔
      ∀ k < m, (shallowSpendingCount R W k : ℝ) < R ^ 2 * Real.log R ^ 3 := by
  constructor
  · intro h k hk
    by_contra hc
    have hn := h.trans (shallowSpendingTime_le_of_count (le_of_not_gt hc))
    have : m ≤ k := by exact_mod_cast hn
    omega
  · intro h
    apply le_iInf
    intro k
    apply le_iInf
    intro hk
    have : m ≤ k := by
      by_contra hmk
      exact (not_lt_of_ge hk) (h k (by omega))
    exact_mod_cast this

theorem le_shallowSpendingTime_of_level {d : ℕ} (R : ℝ) (W : Path d) (m : ℕ)
    (h : (m : ℝ) < R ^ 2 * Real.log R ^ 3) :
    (m : ℕ∞) ≤ shallowSpendingTime R W := by
  apply (le_shallowSpendingTime_iff R W m).2
  intro k hk
  have hc : (shallowSpendingCount R W k : ℝ) ≤ m := by
    exact_mod_cast (shallowSpendingCount_le_succ R W k).trans (by omega : k + 1 ≤ m)
  exact hc.trans_lt h

theorem measurable_shallowSpendingCount {d : ℕ} (R : ℝ) (n : ℕ) :
    Measurable (fun W : Path d => shallowSpendingCount R W n) := by
  simp only [shallowSpendingCount, Finset.card_filter]
  exact Finset.measurable_sum _ (fun k _ => measurable_const.ite
    (isOpen_ball.measurableSet.preimage (measurable_pi_apply k)) measurable_const)

theorem measurableSet_le_shallowSpendingTime {d : ℕ} (R : ℝ) (m : ℕ) :
    MeasurableSet {W : Path d | (m : ℕ∞) ≤ shallowSpendingTime R W} := by
  simp only [le_shallowSpendingTime_iff, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_lt ((measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
    (measurable_shallowSpendingCount R k))
    measurable_const

namespace Demon

/-- Failure of nine-tenths density in an eligible ordinary-time window.
The record used for the count contains precisely the observations through
the end of that window, not a truncated spatial history. -/
def h2DensityFailure {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (p : H2DensityParameters) (T : ℝ) (x : Space d)
    (config : Ω → Configuration d) (π : Policy d (ball x (Real.sqrt T)) E)
    (start : Space d) (clock : Path d → ℕ∞ := spendingTime (Real.sqrt T)) : Set (E × Ω) :=
  {a | ∃ s : ℕ,
    (s + p.window T : ℕ∞) ≤ clock
      (fun k => path (config a.2).1 π a.1 start k - x) ∧
    path (config a.2).1 π a.1 start s ∈ ball x (H2DensityParameters.innerRadius d T) ∧
    10 * p.count T (observation config π start (s + p.window T) a).2 s (p.window T)
      < 9 * p.window T}

theorem measurableSet_h2DensityFailure_for_clock {d : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (p : H2DensityParameters) (T : ℝ) (x : Space d)
    {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d (ball x (Real.sqrt T)) E) (start : Space d)
    (clock : Path d → ℕ∞)
    (hclock : ∀ m : ℕ, MeasurableSet {W : Path d | (m : ℕ∞) ≤ clock W}) :
    MeasurableSet (h2DensityFailure p T x config π start clock) := by
  have hw : Measurable (fun a : E × Ω => path (config a.2).1 π a.1 start) :=
    (measurable_path π isOpen_ball.measurableSet start).comp
      ((hc.comp measurable_snd).prodMk measurable_fst)
  have hz : Measurable (fun a : E × Ω =>
      fun k => path (config a.2).1 π a.1 start k - x) :=
    measurable_pi_lambda _ (fun k => ((measurable_pi_apply k).comp hw).sub measurable_const)
  unfold h2DensityFailure
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  exact ((hclock (s + p.window T)).preimage hz).inter
    ((isOpen_ball.measurableSet.preimage ((measurable_pi_apply s).comp hw)).inter
      (measurableSet_lt (measurable_const.mul ((p.measurable_count T s (p.window T)).comp
        (measurable_snd.comp (measurable_observation hc π isOpen_ball.measurableSet
          start (s + p.window T))))) measurable_const))


theorem measurableSet_h2DensityFailure {d : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (p : H2DensityParameters) (T : ℝ) (x : Space d)
    {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d (ball x (Real.sqrt T)) E) (start : Space d) :
    MeasurableSet (h2DensityFailure p T x config π start) :=
  measurableSet_h2DensityFailure_for_clock p T x hc π start _
    (measurableSet_le_deepSpendingTime (Real.sqrt T))

/-- Historical depth-3 clock, retained explicitly for older two-block arguments. -/
abbrev shallowH2DensityFailure {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (p : H2DensityParameters) (T : ℝ) (x : Space d)
    (config : Ω → Configuration d) (π : Policy d (ball x (Real.sqrt T)) E)
    (start : Space d) : Set (E × Ω) :=
  h2DensityFailure p T x config π start (shallowSpendingTime (Real.sqrt T))

end Demon

/-- The quantified stochastic input. The seed law is independent of the PPP.
The initial point need not be the domain center or even lie in the domain. -/
def H2DensityAtScale {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d)
    (p : H2DensityParameters) (T : ℝ)
    (clock : Path d → ℕ∞ := spendingTime (Real.sqrt T)) : Prop :=
  ∀ (E : Type) [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (x start : Space d) (π : Demon.Policy d (ball x (Real.sqrt T)) E),
    (ν.prod μ) (Demon.h2DensityFailure p T x config π start clock) ≤
      ENNReal.ofReal (Real.exp (-p.tailConstant * Real.log T ^ 2))

/-- Explicit historical hypothesis. This is weaker than the depth-10-clock H2. -/
abbrev ShallowH2DensityAtScale {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d)
    (p : H2DensityParameters) (T : ℝ) : Prop :=
  H2DensityAtScale μ config p T (shallowSpendingTime (Real.sqrt T))

def H2Density {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (p : H2DensityParameters) : Prop :=
  ∀ T : ℝ, p.minScale ≤ T → H2DensityAtScale μ config p T

/-- Finite-scale version for use in strong induction. -/
def H2DensityBelow {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (p : H2DensityParameters)
    (H : ℝ) : Prop :=
  ∀ T : ℝ, p.minScale ≤ T → T < H → H2DensityAtScale μ config p T

end Capacity
