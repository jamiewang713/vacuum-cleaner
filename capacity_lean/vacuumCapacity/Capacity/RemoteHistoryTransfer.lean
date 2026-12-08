import Capacity.SpatialThickeningKernel
import Capacity.TerminalClearance

/-! Exact cost of restoring an omitted part of the history in the original escape event.

The bounds are consequences of H1, not remote-avoidance assumptions. The explicit error
need not be small for an arbitrary remote set. Applying the lower capacity comparison to
the stopped history still requires controlling this error from its actual stopping rule.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Parameters

def remoteInteraction {d : ℕ} (p : Parameters d) (B : Set (Space d)) : Set (Path d) :=
  {v | ∃ n ∈ Finset.Ioc 0 ⌊3 * p.R ^ 2⌋₊,
    v n ∈ cthickening (p.L - p.a + (n : ℝ) ^ (4 * p.xi)) B}

def remoteInteractionBound {d : ℕ} (p : Parameters d) (C : ℝ)
    (B : Set (Space d)) (u : Space d) : ℝ≥0∞ :=
  ∑ n ∈ Finset.Ioc 0 ⌊3 * p.R ^ 2⌋₊,
    ∫⁻ z in cthickening (Real.sqrt d) B,
      ∫⁻ w in ball z (p.L - p.a + (n : ℝ) ^ (4 * p.xi) + 3 * Real.sqrt d),
        ENNReal.ofReal C * spatialTransitionKernel d n u w

theorem measurableSet_remoteInteraction {d : ℕ} (p : Parameters d) (B : Set (Space d)) :
    MeasurableSet (p.remoteInteraction B) := by
  simp only [remoteInteraction, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter
    (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply n))

/-- Both the obstacle avoidance and the full terminal clearance interval are retained. -/
theorem escape_union_of_no_remoteInteraction {d : ℕ} (p : Parameters d)
    (hfirst : 1 ≤ p.r ^ 2 / 2) (haL : p.a ≤ p.L) (A B : Set (Space d)) :
    p.escapeEvent (p.obstacle A) \ p.remoteInteraction B ⊆
      p.escapeEvent (p.obstacle (A ∪ B)) := by
  rintro v ⟨hv, hremote⟩
  have htime (n : ℕ) (hn : 1 ≤ n) (hN : (n : ℝ) ≤ 3 * p.R ^ 2) :
      n ∈ Finset.Ioc 0 ⌊3 * p.R ^ 2⌋₊ :=
    Finset.mem_Ioc.mpr ⟨by omega, Nat.le_floor hN⟩
  have havoid (n : ℕ) (hn : 1 ≤ n) (hN : (n : ℝ) ≤ 3 * p.R ^ 2) :
      v n ∉ cthickening (p.L - p.a + (n : ℝ) ^ (4 * p.xi)) B :=
    fun hmem => hremote ⟨n, htime n hn hN, hmem⟩
  refine ⟨?_, ?_, hv.2.2⟩
  · intro n hn hN hmem
    have hN3 : (n : ℝ) ≤ 3 * p.R ^ 2 := by nlinarith [sq_nonneg p.R]
    rw [obstacle, cthickening_union] at hmem
    rcases hmem with hA | hB
    · exact hv.1 n hn hN hA
    · exact havoid n hn hN3 (cthickening_mono
        (le_add_of_nonneg_right (by positivity)) B hB)
  · intro n hn hN
    have hn1 : 1 ≤ n := by exact_mod_cast hfirst.trans hn
    have hfar : ENNReal.ofReal ((n : ℝ) ^ (4 * p.xi)) < infEDist (v n) (p.obstacle B) := by
      by_contra hbad
      have hnear : v n ∈ cthickening ((n : ℝ) ^ (4 * p.xi)) (p.obstacle B) :=
        le_of_not_gt hbad
      have hsum := cthickening_cthickening_subset
        (show 0 ≤ (n : ℝ) ^ (4 * p.xi) by positivity) (sub_nonneg.mpr haL) B hnear
      exact havoid n hn1 hN (by simpa only [add_comm] using hsum)
    rw [obstacle, cthickening_union, infEDist_union]
    exact lt_min (hv.2.1 n hn hN) hfar

theorem remoteInteraction_le_spatial_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (haL : p.a ≤ p.L)
    {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] (B : Set (Space d)) :
    law u (p.remoteInteraction B) ≤ p.remoteInteractionBound C B u := by
  let I := Finset.Ioc 0 ⌊3 * p.R ^ 2⌋₊
  let E (n : ℕ) := cthickening (p.L - p.a + (n : ℝ) ^ (4 * p.xi)) B
  have heq : p.remoteInteraction B = ⋃ n ∈ I, (fun v : Path d => v n) ⁻¹' E n := by
    ext v
    simp [remoteInteraction, I, E]
  rw [heq]
  apply (measure_biUnion_finset_le I (fun n => (fun v : Path d => v n) ⁻¹' E n)).trans
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hn
  have hnT : (n : ℝ) < p.T :=
    ((by exact_mod_cast hnN : (n : ℝ) ≤ ⌊3 * p.R ^ 2⌋₊).trans
      (Nat.floor_le (by positivity))).trans_lt (p.three_R_sq_lt_T hp)
  rw [← transitionLaw_apply _ _ _ isClosed_cthickening.measurableSet]
  exact hH1.transition_cthickening_le_spatial_integral (by have := hp.1; omega)
    (by omega) hnT u B (add_nonneg (sub_nonneg.mpr haL) (by positivity))

/-- A quantitative local-to-full escape comparison. The same full source escape event
occurs on the right. No smallness of the displayed deterministic integral is assumed. -/
theorem escape_le_full_add_remote_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (haL : p.a ≤ p.L)
    {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] (A B : Set (Space d)) :
    law u (p.escapeEvent (p.obstacle A)) ≤
      law u (p.escapeEvent (p.obstacle (A ∪ B))) + p.remoteInteractionBound C B u := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hexp := Real.add_one_le_exp ((d : ℝ) ^ 2)
  have hr3 : 3 ≤ p.r := by nlinarith [hp.2.2.1]
  have hfirst : 1 ≤ p.r ^ 2 / 2 := by nlinarith
  have hsub : p.escapeEvent (p.obstacle A) ⊆
      p.escapeEvent (p.obstacle (A ∪ B)) ∪ p.remoteInteraction B := by
    intro v hv
    by_cases hb : v ∈ p.remoteInteraction B
    · exact Or.inr hb
    · exact Or.inl (p.escape_union_of_no_remoteInteraction hfirst haL A B ⟨hv, hb⟩)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (p.remoteInteraction_le_spatial_bound hp haL hH1 u B)))

end Capacity.Parameters
