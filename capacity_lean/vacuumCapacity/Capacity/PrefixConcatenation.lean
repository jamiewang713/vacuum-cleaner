import Capacity.Definitions
import Capacity.GoodCellStatements
import Mathlib.MeasureTheory.Measure.Prod

/-! The quantitative prefix-preserving concatenation needed for Lemma 5.

`PrefixConcatenationEstimate` is now explicitly authorized as a strengthened
hypothesis for the conditional Lemma 5. Every use is a theorem argument; no
axiom or theorem asserts that the original Poisson model satisfies it. It
strengthens proximity-only concatenation by preserving the actual prefix.
The generic recursion takes a fresh-block probability bound. Its derivation
from the stated Brownian coupling is proved in BrownianCleanerBlock.lean,
and AnnularCoupledRung.lean discharges it in the complete Lemma 5 proof.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity

def freezePath {d : ℕ} (n : ℕ) (v : Path d) : Path d :=
  fun k => v (min k n)

theorem measurable_freezePath {d : ℕ} (n : ℕ) :
    Measurable (freezePath (d := d) n) := by
  exact measurable_pi_lambda _ (fun k => measurable_pi_apply (min k n))

/-- The first component is the actual full path, not a nearby copy of its past. -/
def prefixJoin {d : ℕ} (n : ℕ) (p : Path d × Path d) : Path d :=
  fun k => if k ≤ n then p.1 k else p.1 n + p.2 (k - n)

theorem prefixJoin_eq_prefix {d : ℕ} (n : ℕ) (p : Path d × Path d)
    {k : ℕ} (hk : k ≤ n) : prefixJoin n p k = p.1 k := by
  simp only [prefixJoin, if_pos hk]

theorem prefixJoin_eq_suffix {d : ℕ} (n : ℕ) (p : Path d × Path d)
    {s : ℕ} (hs : 1 ≤ s) : prefixJoin n p (n + s) = p.1 n + p.2 s := by
  simp only [prefixJoin, if_neg (show ¬n + s ≤ n by omega), Nat.add_sub_cancel_left]

theorem measurable_prefixJoin {d : ℕ} (n : ℕ) :
    Measurable (prefixJoin (d := d) n) := by
  apply measurable_pi_lambda
  intro k
  by_cases hk : k ≤ n
  · simpa only [prefixJoin, if_pos hk, Function.comp_def] using
      (measurable_pi_apply k).comp (measurable_fst (α := Path d) (β := Path d))
  · simp only [prefixJoin, if_neg hk]
    fun_prop

/-- A law-level coupling witness. Its existence with a small displacement tail
is a separate target. No conditional tail estimate is included or needed. -/
structure PrefixConcatenationLaw {d : ℕ} (law : Parameters.FreshLaw d)
    (start : Space d) (n : ℕ) (γ : Measure (Path d × Path d)) : Prop where
  probability : IsProbabilityMeasure γ
  actual_law : γ.map Prod.fst = law start
  prefix_suffix_law : γ.map (fun p => (freezePath n p.1, p.2)) =
    ((law start).map (freezePath n)).prod (law 0)

def prefixDiscrepancy {d : ℕ} (n H : ℕ) (error : ℕ → ℝ) :
    Set (Path d × Path d) :=
  {p | ∃ k : ℕ, k ≤ H ∧ error k < dist (p.1 k) (prefixJoin n p k)}

theorem measurableSet_prefixDiscrepancy {d : ℕ} (n H : ℕ) (error : ℕ → ℝ) :
    MeasurableSet (prefixDiscrepancy (d := d) n H error) := by
  unfold prefixDiscrepancy
  simp only [Set.ofPred_exists, Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro k
  exact MeasurableSet.inter (by simp) (measurableSet_lt measurable_const
    (((measurable_pi_apply k).comp measurable_fst).dist
      ((measurable_pi_apply k).comp (measurable_prefixJoin n))))

/-- Existence target at one split, with both properties on the SAME measure. -/
def HasPrefixConcatenationAt {d : ℕ} (law : Parameters.FreshLaw d)
    (start : Space d) (n m : ℕ) (error : ℕ → ℝ) (failure : ℝ≥0∞) : Prop :=
  ∃ γ : Measure (Path d × Path d), PrefixConcatenationLaw law start n γ ∧
    γ (prefixDiscrepancy n (n + m) error) ≤ failure

/-- Explicit strengthened hypothesis matching the manuscript's time-dependent
error and unconditional stretched-log tail, with exact prefix preservation.
Its constants and exponent are explicit. No original-model instance is asserted. -/
def PrefixConcatenationEstimate {d : ℕ} (law : Parameters.FreshLaw d)
    (H : ℕ) (ξ C c : ℝ) : Prop :=
  ∀ (start : Space d) (n m : ℕ), 1 ≤ n → n + m ≤ H →
    HasPrefixConcatenationAt law start n m
      (fun k => ((n : ℝ) + k) ^ (3 * ξ))
      (ENNReal.ofReal (C * Real.exp (-c * Real.log (n : ℝ) ^ 2)))

/-- A finite entrance rung, including avoidance at every positive integer time. -/
def annularRung {d : ℕ} (L : ℝ) (F : Set (Space d)) (n : ℕ) (depth : ℝ) :
    Set (Path d) :=
  {v | (∀ k : ℕ, 1 ≤ k → k ≤ n → v k ∈ ball 0 L ∧ v k ∉ F) ∧
    v n ∈ ball 0 (L - depth)}

theorem measurableSet_annularRung {d : ℕ} (L : ℝ) {F : Set (Space d)}
    (hF : MeasurableSet F) (n : ℕ) (depth : ℝ) :
    MeasurableSet (annularRung L F n depth) := by
  unfold annularRung
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun k : ℕ => MeasurableSet.iInter fun _ : 1 ≤ k =>
      MeasurableSet.iInter fun _ : k ≤ n =>
        (measurableSet_ball.preimage (measurable_pi_apply k)).inter
          (hF.compl.preimage (measurable_pi_apply k))
  · exact measurableSet_ball.preimage (measurable_pi_apply n)

theorem freezePath_mem_annularRung_iff {d : ℕ} (L : ℝ) (F : Set (Space d))
    (n : ℕ) (depth : ℝ) (v : Path d) :
    freezePath n v ∈ annularRung L F n depth ↔ v ∈ annularRung L F n depth := by
  simp only [annularRung, mem_ofPred_eq, freezePath, min_self]
  constructor <;> rintro ⟨h, he⟩ <;> refine ⟨?_, he⟩ <;>
    intro k hk hkn <;> simpa only [min_eq_left hkn] using h k hk hkn

/-- At the final depth and corrected time this is the existing Lemma 5 event,
including its original obstacle-avoidance requirement. -/
theorem annularRung_terminal_eq {d : ℕ} (L : ℝ) (F : Set (Space d)) :
    annularRung L F (annularEntranceTime d L) (L / d) = annularEntranceEvent L F := by
  have hr : L - L / (d : ℝ) = (1 - 1 / (d : ℝ)) * L := by ring
  simp only [annularRung, annularEntranceEvent, hr]

/-- Clearance for the fresh suffix. The margin `δ` absorbs displacement; `w`
is the width of the obstacle shell. The first-block depth is kept separate. -/
def protectedAnnularBlock {d : ℕ} (L w depth δ : ℝ) (n m : ℕ) :
    Set (Path d × Path d) :=
  {p | (∀ s : ℕ, 1 ≤ s → s ≤ m → p.1 n + p.2 s ∈ ball 0 (L - w - δ)) ∧
    p.1 n + p.2 m ∈ ball 0 (L - depth - δ)}

theorem measurableSet_protectedAnnularBlock {d : ℕ} (L w depth δ : ℝ) (n m : ℕ) :
    MeasurableSet (protectedAnnularBlock (d := d) L w depth δ n m) := by
  have hm (s : ℕ) : Measurable (fun p : Path d × Path d => p.1 n + p.2 s) := by
    fun_prop
  unfold protectedAnnularBlock
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun s : ℕ => MeasurableSet.iInter fun _ : 1 ≤ s =>
    MeasurableSet.iInter fun _ : s ≤ m => measurableSet_ball.preimage (hm s)).inter
      (measurableSet_ball.preimage (hm m))

/-- Deterministic transfer: no clearance is imposed on the old prefix.
Exact agreement there is what preserves its avoidance event. -/
theorem annularRung_of_prefixJoin {d : ℕ} {L w a b δ : ℝ}
    {F : Set (Space d)} {n m : ℕ} (hw : 0 ≤ w) (hm : 1 ≤ m)
    (hF : F ⊆ ball 0 L \ ball 0 (L - w)) (p : Path d × Path d)
    (hprefix : p.1 ∈ annularRung L F n a)
    (hfresh : p ∈ protectedAnnularBlock L w b δ n m)
    (hclose : ∀ s : ℕ, 1 ≤ s → s ≤ m →
      dist (p.1 (n + s)) (prefixJoin n p (n + s)) ≤ δ) :
    p.1 ∈ annularRung L F (n + m) b := by
  have hin (s : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m) :
      p.1 (n + s) ∈ ball 0 (L - w) := by
    have hdist := hclose s hs hsm
    rw [prefixJoin_eq_suffix n p hs] at hdist
    have ht := dist_triangle (p.1 (n + s)) (p.1 n + p.2 s) 0
    have hf : dist (p.1 n + p.2 s) 0 < L - w - δ := hfresh.1 s hs hsm
    change dist (p.1 (n + s)) 0 < L - w
    linarith
  refine ⟨?_, ?_⟩
  · intro k hk hkH
    by_cases hkn : k ≤ n
    · exact hprefix.1 k hk hkn
    · have heq : n + (k - n) = k := Nat.add_sub_of_le (by omega)
      have hi := hin (k - n) (by omega) (by omega)
      rw [heq] at hi
      exact ⟨ball_subset_ball (by linarith) hi, fun h => (hF h).2 hi⟩
  · have hdist := hclose m hm le_rfl
    rw [prefixJoin_eq_suffix n p hm] at hdist
    have ht := dist_triangle (p.1 (n + m)) (p.1 n + p.2 m) 0
    have hf : dist (p.1 n + p.2 m) 0 < L - b - δ := hfresh.2
    change dist (p.1 (n + m)) 0 < L - b
    linarith

/-- Independence yields the fresh-step factor. The estimate on the sections
of `E` is an explicit premise, not an assertion of conditional access. -/
theorem PrefixConcatenationLaw.fresh_step_lower {d : ℕ}
    {law : Parameters.FreshLaw d} {start : Space d} {n : ℕ}
    {γ : Measure (Path d × Path d)} (hγ : PrefixConcatenationLaw law start n γ)
    [IsProbabilityMeasure (law start)] [IsProbabilityMeasure (law 0)]
    {S : Set (Path d)} {E : Set (Path d × Path d)} (hS : MeasurableSet S)
    (hE : MeasurableSet E) (hfreezeS : ∀ v, freezePath n v ∈ S ↔ v ∈ S)
    (hfreezeE : ∀ u v, (freezePath n u, v) ∈ E ↔ (u, v) ∈ E)
    (q : ℝ≥0∞) (hfresh : ∀ u ∈ S, q ≤ law 0 {v | (u, v) ∈ E}) :
    q * law start S ≤ γ {p | p.1 ∈ S ∧ p ∈ E} := by
  let ν := (law start).map (freezePath n)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_freezePath n).aemeasurable
  let A : Set (Path d × Path d) := {p | p.1 ∈ S ∧ p ∈ E}
  have hA : MeasurableSet A := (hS.preimage measurable_fst).inter hE
  have hνS : ν S = law start S := by
    rw [Measure.map_apply (measurable_freezePath n) hS]
    congr 1
    ext u
    exact hfreezeS u
  have hmass : γ A = (ν.prod (law 0)) A := by
    have hm : Measurable (fun p : Path d × Path d => (freezePath n p.1, p.2)) :=
      ((measurable_freezePath n).comp measurable_fst).prodMk measurable_snd
    rw [← hγ.prefix_suffix_law, Measure.map_apply hm hA]
    congr 1
    ext p
    simp only [mem_preimage, A, mem_ofPred_eq]
    exact ((hfreezeS p.1).and (hfreezeE p.1 p.2)).symm
  change q * law start S ≤ γ A
  rw [hmass, Measure.prod_apply hA, ← hνS]
  calc
    _ = ∫⁻ u, S.indicator (fun _ => q) u ∂ν := (lintegral_indicator_const hS q).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro u
      by_cases hu : u ∈ S
      · simpa only [A, preimage_ofPred_eq, mem_ofPred_eq, hu, true_and,
          indicator_of_mem hu] using hfresh u hu
      · simp [A, hu]

/-- The exact unconditional rung recursion. Only a fresh-block section bound
and an unconditional discrepancy bound are assumed. No independence of the
discrepancy event, and no error estimate conditioned on success, is used. -/
theorem PrefixConcatenationLaw.annular_rung_recursion {d : ℕ}
    {law : Parameters.FreshLaw d} {start : Space d} {n m : ℕ}
    {γ : Measure (Path d × Path d)} (hγ : PrefixConcatenationLaw law start n γ)
    [IsProbabilityMeasure (law start)] [IsProbabilityMeasure (law 0)]
    {L w a b δ : ℝ} {F : Set (Space d)} (hw : 0 ≤ w) (hm : 1 ≤ m)
    (hF : MeasurableSet F) (hFouter : F ⊆ ball 0 L \ ball 0 (L - w))
    (error : ℕ → ℝ) (hδ : ∀ s : ℕ, 1 ≤ s → s ≤ m → error (n + s) ≤ δ)
    (q failure : ℝ≥0∞)
    (hfresh : ∀ u ∈ annularRung L F n a,
      q ≤ law 0 {v | (u, v) ∈ protectedAnnularBlock L w b δ n m})
    (herror : γ (prefixDiscrepancy n (n + m) error) ≤ failure) :
    q * law start (annularRung L F n a) - failure ≤
      law start (annularRung L F (n + m) b) := by
  have hlower := hγ.fresh_step_lower
    (measurableSet_annularRung L hF n a) (measurableSet_protectedAnnularBlock L w b δ n m)
    (freezePath_mem_annularRung_iff L F n a)
    (fun u v => by simp only [protectedAnnularBlock, mem_ofPred_eq, freezePath, min_self]) q hfresh
  let A : Set (Path d × Path d) :=
    {p | p.1 ∈ annularRung L F n a ∧ p ∈ protectedAnnularBlock L w b δ n m}
  let B : Set (Path d × Path d) := {p | p.1 ∈ annularRung L F (n + m) b}
  have hsub : A ⊆ B ∪ prefixDiscrepancy n (n + m) error := by
    intro p hp
    by_cases he : p ∈ prefixDiscrepancy n (n + m) error
    · exact Or.inr he
    · apply Or.inl
      exact annularRung_of_prefixJoin hw hm hFouter p hp.1 hp.2 (fun s hs hsm =>
        (le_of_not_gt (fun h => he ⟨n + s, by omega, h⟩)).trans (hδ s hs hsm))
  have hB : γ B = law start (annularRung L F (n + m) b) := by
    rw [← hγ.actual_law, Measure.map_apply measurable_fst
      (measurableSet_annularRung L hF (n + m) b)]
    rfl
  apply tsub_le_iff_right.mpr
  exact hlower.trans ((measure_mono hsub).trans
    ((measure_union_le B _).trans (by rw [hB]; exact add_le_add le_rfl herror)))

/-- The existential target suffices for the recursion; the caller need not
choose a particular coupling or assume a conditional error estimate. -/
theorem HasPrefixConcatenationAt.annular_rung_recursion {d : ℕ}
    {law : Parameters.FreshLaw d} {start : Space d} {n m : ℕ}
    [IsProbabilityMeasure (law start)] [IsProbabilityMeasure (law 0)]
    {error : ℕ → ℝ} {failure : ℝ≥0∞}
    (hconcat : HasPrefixConcatenationAt law start n m error failure)
    {L w a b δ : ℝ} {F : Set (Space d)} (hw : 0 ≤ w) (hm : 1 ≤ m)
    (hF : MeasurableSet F) (hFouter : F ⊆ ball 0 L \ ball 0 (L - w))
    (hδ : ∀ s : ℕ, 1 ≤ s → s ≤ m → error (n + s) ≤ δ)
    (q : ℝ≥0∞)
    (hfresh : ∀ u ∈ annularRung L F n a,
      q ≤ law 0 {v | (u, v) ∈ protectedAnnularBlock L w b δ n m}) :
    q * law start (annularRung L F n a) - failure ≤
      law start (annularRung L F (n + m) b) := by
  obtain ⟨γ, hγ, herror⟩ := hconcat
  exact hγ.annular_rung_recursion hw hm hF hFouter error hδ q failure hfresh herror

/-- Specialization to the manuscript's exact error profile and time range.
`hconcat` is the explicitly adopted strengthened hypothesis. `hfresh` is
a visible intermediate premise, not an additional model assumption; a full
Lemma 5 proof must derive it from the stated Brownian comparison. -/
theorem PrefixConcatenationEstimate.annular_rung_recursion {d : ℕ}
    {law : Parameters.FreshLaw d} {H n m : ℕ} {ξ C c : ℝ}
    (hconcat : PrefixConcatenationEstimate law H ξ C c)
    (start : Space d) [IsProbabilityMeasure (law start)] [IsProbabilityMeasure (law 0)]
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hH : n + m ≤ H)
    {L w a b δ : ℝ} {F : Set (Space d)} (hw : 0 ≤ w)
    (hF : MeasurableSet F) (hFouter : F ⊆ ball 0 L \ ball 0 (L - w))
    (hδ : ∀ s : ℕ, 1 ≤ s → s ≤ m → (2 * (n : ℝ) + s) ^ (3 * ξ) ≤ δ)
    (q : ℝ≥0∞)
    (hfresh : ∀ u ∈ annularRung L F n a,
      q ≤ law 0 {v | (u, v) ∈ protectedAnnularBlock L w b δ n m}) :
    q * law start (annularRung L F n a) -
        ENNReal.ofReal (C * Real.exp (-c * Real.log (n : ℝ) ^ 2)) ≤
      law start (annularRung L F (n + m) b) := by
  apply (hconcat start n m hn hH).annular_rung_recursion hw hm hF hFouter ?_ q hfresh
  intro s hs hsm
  have heq : (n : ℝ) + ((n + s : ℕ) : ℝ) = 2 * (n : ℝ) + s := by
    push_cast
    ring
  simpa only [heq] using hδ s hs hsm

end Capacity
