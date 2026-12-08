import Paper62.EscapeHistory
import Mathlib.Data.Pi.Interval

/-! The buffered lattice sum and unbuffered spatial integral of §3.2,
including measurability for the prospective history at a moving shell. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

def capacityGridPoint {d : ℕ} (k : GridIndex d) : Space d :=
  WithLp.toLp 2 (fun i => (k i : ℝ) / (2 * Real.sqrt d))

def capacityGrid {d : ℕ} (x : Space d) (r : ℝ) : Finset (GridIndex d) :=
  (Finset.Icc (fun i => ⌈(x i-2*r) * (2 * Real.sqrt d)⌉) (fun i => ⌊(x i+2*r) * (2 * Real.sqrt d)⌋)).filter
    (fun k => capacityGridPoint k ∈ ball x (2*r))

theorem mem_capacityGrid {d : ℕ} (hd : 0 < d) (x : Space d) (r : ℝ) (k : GridIndex d) :
    k ∈ capacityGrid x r ↔ capacityGridPoint k ∈ ball x (2*r) := by
  rw [capacityGrid,Finset.mem_filter,and_iff_right_iff_imp,Finset.mem_Icc]
  intro h
  have pos : 0 < 2 * Real.sqrt d := by positivity
  have coord (i : Fin d) : |(k i : ℝ)/(2 * Real.sqrt d)-x i| < 2*r :=
    (PiLp.dist_apply_le (p := 2) (capacityGridPoint k) x i).trans_lt h
  constructor
  · intro i
    apply Int.ceil_le.mpr
    apply (le_div_iff₀ pos).mp
    linarith [(abs_lt.mp (coord i)).1]
  · intro i
    apply Int.le_floor.mpr
    apply (div_le_iff₀ pos).mp
    linarith [(abs_lt.mp (coord i)).2]

theorem capacityGridPoint_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (capacityGridPoint (d := d)) := by
  intro k j he
  funext i
  have h : (k i : ℝ)/(2 * Real.sqrt d) = (j i : ℝ)/(2 * Real.sqrt d) := congrArg (fun x : Space d => x i) he
  exact_mod_cast (div_left_inj' (show (2 * Real.sqrt d : ℝ) ≠ 0 by positivity)).mp h

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def bufferedEscapeCapacity (μ : Measure Ω) (cfg : Ω → Configuration d) (D U : Set (Space d))
    (x : Space d) (r : ℝ) (A : Set (Space d)) (m H : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ capacityGrid x r, if capacityGridPoint k ∈ cthickening 1 A then
    bufferedEscapeProbability μ cfg D U (ball x (3*r)) A m H (capacityGridPoint k) else 0

def unbufferedEscapeCapacity (μ : Measure Ω) (cfg : Ω → Configuration d) (D U : Set (Space d))
    (x : Space d) (s : ℝ) (A : Set (Space d)) (m H : ℕ) : ℝ≥0∞ :=
  ∫⁻ z in A ∩ ball x (2*s), escapeProbability μ cfg D U (ball x (2*s)) A m H z

theorem measurable_bufferedEscapeCapacity {X : Type*} [MeasurableSpace X] {μ : Measure Ω} [SFinite μ]
    {cfg : Ω → Configuration d} (hc : Measurable cfg) (D : Set (Space d)) {U : Set (Space d)} (hU : MeasurableSet U)
    (x : Space d) (r : ℝ) (A : X → Set (Space d))
    (m1 : MeasurableSet {p : X × Space d | p.2 ∈ cthickening 1 (A p.1)})
    (m5 : MeasurableSet {p : X × Space d | p.2 ∈ cthickening 5 (A p.1)}) (m H : ℕ) :
    Measurable (fun t => bufferedEscapeCapacity μ cfg D U x r (A t) m H) := by
  apply Finset.measurable_fun_sum
  intro k _
  apply Measurable.ite (m1.preimage (measurable_id.prodMk (measurable_const (a := capacityGridPoint k)))) _ measurable_const
  exact measurable_escapeProbability hc _ (hU.inter isClosed_cthickening.measurableSet.compl)
    isClosed_cthickening.measurableSet _ m5 measurable_const m H

theorem measurable_unbufferedEscapeCapacity {X : Type*} [MeasurableSpace X] {μ : Measure Ω} [SFinite μ]
    {cfg : Ω → Configuration d} (hc : Measurable cfg) (D : Set (Space d)) {U : Set (Space d)} (hU : MeasurableSet U)
    (x : Space d) (s : ℝ) (A : X → Set (Space d)) (ma : MeasurableSet {p : X × Space d | p.2 ∈ A p.1})
    (m H : ℕ) : Measurable (fun t => unbufferedEscapeCapacity μ cfg D U x s (A t) m H) := by
  let Q := ball x (2*s)
  let E := {p : X × Space d | p.2 ∈ A p.1 ∩ Q}
  have me : MeasurableSet E := ma.inter (measurableSet_ball.preimage measurable_snd)
  let f (p : X × Space d) := escapeProbability μ cfg D U Q (A p.1) m H p.2
  have mf : Measurable f := measurable_escapeProbability hc D hU measurableSet_ball (fun p : X × Space d => A p.1)
    (ma.preimage (measurable_fst.fst.prodMk measurable_snd)) measurable_snd m H
  have mt (t : X) : MeasurableSet (A t ∩ Q) := me.preimage (measurable_const.prodMk measurable_id)
  have he (t : X) : unbufferedEscapeCapacity μ cfg D U x s (A t) m H = ∫⁻ z, E.indicator f (t,z) := by
    rw [unbufferedEscapeCapacity,← lintegral_indicator (mt t)]
    rfl
  simp_rw [he]
  exact (mf.indicator me).lintegral_prod_right'

theorem measurable_prospective_capacities {n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure Ω} [SFinite μ]
    {cfg : Ω → Configuration d} (hc : Measurable cfg) {D U : Set (Space d)} (hD : Bornology.IsBounded D)
    (hU : MeasurableSet U) (x : Space d) (r : ℝ) {h : X → QueryHistory d n} (mh : Measurable h)
    {c : X → Space d} {l : X → ℝ} (mc : Measurable c) (ml : Measurable l) (m H : ℕ) :
    let A (t : X) := prospectiveSweep D (h t) (c t) (l t)
    Measurable (fun t => bufferedEscapeCapacity μ cfg D U x r (A t) m H) ∧
      Measurable (fun t => unbufferedEscapeCapacity μ cfg D U x r (A t) m H) := by
  intro A
  have mb (b : ℝ) (hb : 0 ≤ b) : MeasurableSet {p : X × Space d | p.2 ∈ cthickening b (A p.1)} :=
    measurableSet_near_prospectiveSweep hD (mh.comp measurable_fst) (mc.comp measurable_fst)
      measurable_snd (ml.comp measurable_fst) hb
  have e (t : X) : cthickening 0 (A t) = A t := by
    rw [cthickening_zero,(isClosed_prospectiveSweep D (h t) (c t) (l t)).closure_eq]
  exact ⟨measurable_bufferedEscapeCapacity hc D hU x r A (mb 1 (by norm_num)) (mb 5 (by norm_num)) m H,
    measurable_unbufferedEscapeCapacity hc D hU x r A (by simpa only [e] using mb 0 le_rfl) m H⟩

end Capacity.Paper62
