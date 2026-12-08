import Paper62.CutoffWalk
import Capacity.NoiseTailLaw

/-! Early agreement under the common innovations of Lemma 2.2. A deterministic
prefix may contain any number of resets. All its positions count for sparsity. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

def SparseCutoffState {d : ℕ} (a H : ℝ) (s : Space d × Set (Space d)) : Prop :=
  ∃ (x : Space d) (q : ℕ → Configuration d) (θ : ℕ → sphere (0 : Space d) 1) (n : ℕ),
    cutoffRun a (x,∅) q θ n = s ∧ sparsePositions a H (fun i => (cutoffRun a (x,∅) q θ i).1) n

theorem cutoffRun_congr {d : ℕ} (a : ℝ) (s : Space d × Set (Space d))
    {q q' : ℕ → Configuration d} {θ θ' : ℕ → sphere (0 : Space d) 1} {n : ℕ}
    (hq : ∀ i < n, q i = q' i) (hθ : ∀ i < n, θ i = θ' i) :
    cutoffRun a s q θ n = cutoffRun a s q' θ' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cutoffRun, cutoffRun, ih (fun i hi => hq i (by omega)) (fun i hi => hθ i (by omega)),
      hq n (by omega), hθ n (by omega)]

private theorem SparseCutoffState.step {d : ℕ} {a H : ℝ} {s : Space d × Set (Space d)}
    (hs : SparseCutoffState a H s) (v : Configuration d) (e : sphere (0 : Space d) 1) :
    SparseCutoffState a (H+1) (cutoffStep a s v e) := by
  obtain ⟨x, q, θ, n, rfl, hs⟩ := hs
  let q' := Function.update q n v
  let θ' := Function.update θ n e
  let Y := cutoffRun a (x,∅) q θ
  let Y' := cutoffRun a (x,∅) q' θ'
  have he (i : ℕ) (hi : i ≤ n) : Y' i = Y i := cutoffRun_congr a _
    (fun k hk => Function.update_of_ne (by omega : k ≠ n) ..)
    (fun k hk => Function.update_of_ne (by omega : k ≠ n) ..)
  refine ⟨x, q', θ', n+1, ?_, ?_⟩
  · change cutoffStep a (Y' n) (q' n) (θ' n) = _
    rw [he n le_rfl]
    simp [q', θ', Y]
  · intro y u hu
    let P (i : ℕ) := dist (Y' i).1 y < u*a
    have hprefix : (Finset.range (n+1)).filter P =
        (Finset.range (n+1)).filter (fun i => dist (Y i).1 y < u*a) := by
      apply Finset.filter_congr
      intro i hi
      simp [P, he i (by have := Finset.mem_range.mp hi; omega)]
    have hadd : ((Finset.range (n+1+1)).filter P).card ≤ ((Finset.range (n+1)).filter P).card+1 := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split
      · exact Finset.card_insert_le _ _
      · omega
    rw [hprefix] at hadd
    have hu' : (1 : ℝ) ≤ u^4 := one_le_pow₀ hu
    have hprev := hs y u hu
    change (((Finset.range (n+1+1)).filter P).card : ℝ) ≤ _
    apply (show (((Finset.range (n+1+1)).filter P).card : ℝ) ≤
      (((Finset.range (n+1)).filter (fun i => dist (Y i).1 y < u*a)).card : ℝ)+1 by exact_mod_cast hadd).trans
    change (((Finset.range (n+1)).filter (fun i => dist (Y i).1 y < u*a)).card : ℝ) ≤ H*u^4 at hprev
    linarith

private theorem SparseCutoffState.run {d : ℕ} {a H : ℝ} {s : Space d × Set (Space d)}
    (hs : SparseCutoffState a H s) (q : ℕ → Configuration d) (θ : ℕ → sphere (0 : Space d) 1) (n : ℕ) :
    SparseCutoffState a (H+n) (cutoffRun a s q θ n) := by
  induction n with
  | zero => simpa [cutoffRun] using hs
  | succ n ih => simpa only [Nat.cast_succ, ← add_assoc, cutoffRun] using ih.step (q n) (θ n)

theorem SparseCutoffState.measurableHistory {d : ℕ} {a H : ℝ} {s : Space d × Set (Space d)}
    (hs : SparseCutoffState a H s) : MeasurableSet s.2 := by
  obtain ⟨x, q, θ, n, rfl, _⟩ := hs
  have h := (cutoffRun_measurable (Ω := Unit) a x MeasurableSet.empty
    (q := fun i _ => q i) (θ := fun i _ => θ i) (fun _ => measurable_const)
    (fun _ => measurable_const) n).2
  exact h.preimage ((measurable_const (a := ())).prodMk measurable_id)

private theorem SparseCutoffState.next_disagreement {d : ℕ} (hd : 0 < d) {H : ℝ}
    {s : Space d × Set (Space d)} (hs : SparseCutoffState (unitVolumeRadius d) H s)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (θ : Ω → sphere (0 : Space d) 1) :
    μ {ω | (cutoffStep (unitVolumeRadius d) s (config ω) (θ ω)).1 ≠
        s.1 + freeCutoffIncrement (unitVolumeRadius d) (config ω) (θ ω)} ≤
      ENNReal.ofReal (H * (2.1 : ℝ)^4 * (1.05*Real.sqrt 3/2)^d) := by
  obtain ⟨x, q, e, n, rfl, h⟩ := hs
  exact cutoffRun_sparse_next_disagreement hd x q e n hp θ h

/-- Integrate a one-coordinate estimate after revealing the strictly earlier
coordinates. A test may use the whole prefix in choosing its measurable section. -/
theorem next_noise_test_le {A : Type*} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] (j : ℕ) {E : Set ((ℕ → A) × A)} (hE : MeasurableSet E)
    (hpast : ∀ w w' : ℕ → A, (∀ i < j, w i = w' i) → ∀ y, ((w,y) ∈ E ↔ (w',y) ∈ E))
    {δ : ℝ≥0∞} (hsec : ∀ w, ν {y | (w,y) ∈ E} ≤ δ) :
    Measure.infinitePi (fun _ : ℕ => ν) {w | (w,w j) ∈ E} ≤ δ := by
  let π := Measure.infinitePi (fun _ : ℕ => ν)
  obtain ⟨a, _⟩ := nonempty_of_measure_ne_zero (μ := ν) (s := univ) (by simp)
  let lift (p : Finset.range j → A) (i : ℕ) := if h : i ∈ Finset.range j then p ⟨i,h⟩ else a
  have hl : Measurable lift := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ Finset.range j
    · simpa only [lift, dif_pos h] using (measurable_pi_apply (⟨i,h⟩ : Finset.range j) (X := fun _ => A))
    · simpa only [lift, dif_neg h] using (measurable_const (a := a) : Measurable (fun _ : Finset.range j → A => a))
  let B := {p : (Finset.range j → A) × A | (lift p.1,p.2) ∈ E}
  have hB : MeasurableSet B := hE.preimage ((hl.comp measurable_fst).prodMk measurable_snd)
  have hi : IndepFun (noisePrefix j) (fun w : ℕ → A => w j) π := by
    simpa only [Function.comp_def, id_eq, noiseTail, add_zero] using
      (noisePrefix_indep_tail ν j).comp measurable_id (measurable_pi_apply (0 : ℕ))
  have hjoint := hi.map_prod_eq_prod_map_map (measurable_noisePrefix j).aemeasurable
    (measurable_pi_apply j).aemeasurable
  have he : {w | (w,w j) ∈ E} = (fun w => (noisePrefix j w,w j)) ⁻¹' B := by
    ext w
    apply hpast
    intro i hi'
    simp only [lift, dif_pos (Finset.mem_range.mpr hi'), noisePrefix]
  change π _ ≤ _
  rw [he, ← Measure.map_apply ((measurable_noisePrefix j).prodMk (measurable_pi_apply j)) hB,
    hjoint, show π.map (fun w => w j) = ν from Measure.infinitePi_map_eval _ _, Measure.prod_apply hB]
  let : IsProbabilityMeasure (π.map (noisePrefix j)) :=
    Measure.isProbabilityMeasure_map (measurable_noisePrefix j).aemeasurable
  exact (lintegral_mono (fun p => hsec (lift p))).trans (by simp)

/-- The cutoff run generated from the proposal and auxiliary direction in
each coordinate of the shared innovation stream. -/
def sampledCutoffRun {d : ℕ} {Ω : Type*} (a : ℝ) (config : Ω → Configuration d)
    (s : Space d × Set (Space d)) (w : ℕ → Ω × sphere (0 : Space d) 1) :=
  cutoffRun a s (fun j => config (w j).1) (fun j => (w j).2)

private abbrev QuerySample (d : ℕ) (Ω : Type*) := Ω × sphere (0 : Space d) 1

/-- Bound the probability that any of the next `m` increments differs from
the history-free increment on the same proposal. The occupancy cost includes
the new centers even if no sparsity test is performed after the start. -/
theorem cutoffRun_disagreement_through {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (hc : Measurable config) {H : ℝ}
    {s : Space d × Set (Space d)} (hs : SparseCutoffState (unitVolumeRadius d) H s) (m : ℕ) :
    let a := unitVolumeRadius d
    let Y := sampledCutoffRun a config s
    cutoffInnovationLaw hd μ {w | ∃ j < m, (Y w (j+1)).1 ≠
      (Y w j).1 + freeCutoffIncrement a (config (w j).1) (w j).2} ≤
      (m : ℝ≥0∞) * ENNReal.ofReal ((H+m)*(2.1 : ℝ)^4*(1.05*Real.sqrt 3/2)^d) := by
  intro a Y
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  let δ (j : ℕ) := ENNReal.ofReal ((H+j)*(2.1 : ℝ)^4*(1.05*Real.sqrt 3/2)^d)
  let E (j : ℕ) := {p : (ℕ → QuerySample d Ω) × QuerySample d Ω |
    (cutoffStep a (Y p.1 j) (config p.2.1) p.2.2).1 ≠
      (Y p.1 j).1 + freeCutoffIncrement a (config p.2.1) p.2.2}
  have hE (j : ℕ) : MeasurableSet (E j) := by
    have hq (k : ℕ) : Measurable (fun p : (ℕ → QuerySample d Ω) × QuerySample d Ω => config (p.1 k).1) :=
      hc.comp (measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst))
    have he (k : ℕ) : Measurable (fun p : (ℕ → QuerySample d Ω) × QuerySample d Ω => (p.1 k).2) :=
      measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst)
    have hY := cutoffRun_measurable a s.1 hs.measurableHistory hq he j
    have hcfg : Measurable (fun p : (ℕ → QuerySample d Ω) × QuerySample d Ω => config p.2.1) :=
      hc.comp (measurable_fst.comp measurable_snd)
    have hdir : Measurable (fun p : (ℕ → QuerySample d Ω) × QuerySample d Ω => p.2.2) :=
      measurable_snd.comp measurable_snd
    have hstep := (cutoffStep_measurable a (x := fun p => (Y p.1 j).1)
      (F := fun p => (Y p.1 j).2) hY.1 hY.2 hcfg hdir).1
    have hfree := (cutoffStep_measurable a (x := fun _ => 0) (F := fun _ => ∅)
      measurable_const (by simp) hcfg hdir).1
    exact (measurableSet_eq_fun hstep (hY.1.add hfree)).compl
  have hprob (j : ℕ) : cutoffInnovationLaw hd μ {w | (w,w j) ∈ E j} ≤ δ j := by
    apply next_noise_test_le ν j (hE j)
    · intro w w' hw y
      have he : Y w j = Y w' j := cutoffRun_congr a s
        (fun i hi => congrArg (fun z : QuerySample d Ω => config z.1) (hw i hi))
        (fun i hi => congrArg Prod.snd (hw i hi))
      exact Iff.of_eq (congrArg (fun st : Space d × Set (Space d) =>
        (cutoffStep a st (config y.1) y.2).1 ≠ st.1 + freeCutoffIncrement a (config y.1) y.2) he)
    · intro w
      have hS := hs.run (fun k => config (w k).1) (fun k => (w k).2) j
      have hM := (hE j).preimage (measurable_prodMk_left (x := w))
      change (μ.prod (uniformDirection d)) ((fun y => (w,y)) ⁻¹' E j) ≤ _
      rw [Measure.prod_apply_symm hM]
      exact (lintegral_mono (fun e => hS.next_disagreement hd hp (fun _ => e))).trans (by simp [δ])
  have hsub : {w | ∃ j < m, (Y w (j+1)).1 ≠ (Y w j).1 + freeCutoffIncrement a (config (w j).1) (w j).2} ⊆
      ⋃ j ∈ Finset.range m, {w | (w,w j) ∈ E j} := by
    rintro w ⟨j, hj, h⟩
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, h⟩
  apply ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans
  have hle (j : ℕ) (hj : j ∈ Finset.range m) : δ j ≤ δ m := by
    apply ENNReal.ofReal_le_ofReal
    have h : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
    gcongr
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum (fun j hj => (hprob j).trans (hle j hj))

private theorem SparseCutoffState.fresh {d : ℕ} {a H : ℝ} {s : Space d × Set (Space d)}
    (hs : SparseCutoffState a H s) : SparseCutoffState a 1 (s.1,∅) := by
  obtain ⟨_, q, θ, _, _, _⟩ := hs
  refine ⟨s.1, q, θ, 0, rfl, ?_⟩
  intro x u hu
  have h := Finset.card_filter_le (Finset.range (0+1))
    (fun i => dist (cutoffRun a (s.1,∅) q θ i).1 x < u*a)
  have h' : (((Finset.range (0+1)).filter
      (fun i => dist (cutoffRun a (s.1,∅) q θ i).1 x < u*a)).card : ℝ) ≤ 1 := by
    exact_mod_cast (h.trans (by simp))
  simpa only [one_mul] using h'.trans (one_le_pow₀ hu)

/-- A cutoff continuation and a fresh cutoff walk begun at its tip have the
same relative proposals and fallback directions. This bound controls their
first unequal increment up to each finite horizon. -/
theorem cutoff_common_increment_error {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (hc : Measurable config) {H : ℝ}
    {s : Space d × Set (Space d)} (hs : SparseCutoffState (unitVolumeRadius d) H s) (m : ℕ) :
    let Y := sampledCutoffRun (unitVolumeRadius d) config
    cutoffInnovationLaw hd μ {w | ∃ j < m,
      (Y s w (j+1)).1 - (Y s w j).1 ≠ (Y (s.1,∅) w (j+1)).1 - (Y (s.1,∅) w j).1} ≤
      (m : ℝ≥0∞) * ENNReal.ofReal ((H+m)*(2.1 : ℝ)^4*(1.05*Real.sqrt 3/2)^d) +
      (m : ℝ≥0∞) * ENNReal.ofReal ((1+m)*(2.1 : ℝ)^4*(1.05*Real.sqrt 3/2)^d) := by
  intro Y
  let F (st : Space d × Set (Space d)) := {w | ∃ j < m, (Y st w (j+1)).1 ≠ (Y st w j).1 +
    freeCutoffIncrement (unitVolumeRadius d) (config (w j).1) (w j).2}
  apply (measure_mono (t := F s ∪ F (s.1,∅)) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (cutoffRun_disagreement_through hd hp hc hs m)
      (cutoffRun_disagreement_through hd hp hc hs.fresh m)))
  rintro w ⟨j,hj,hne⟩
  by_contra h
  have h₁ : (Y s w (j+1)).1 = (Y s w j).1 +
      freeCutoffIncrement (unitVolumeRadius d) (config (w j).1) (w j).2 := by
    by_contra hbad
    exact h (Or.inl ⟨j,hj,hbad⟩)
  have h₂ : (Y (s.1,∅) w (j+1)).1 = (Y (s.1,∅) w j).1 +
      freeCutoffIncrement (unitVolumeRadius d) (config (w j).1) (w j).2 := by
    by_contra hbad
    exact h (Or.inr ⟨j,hj,hbad⟩)
  exact hne (by rw [h₁,h₂]; abel)

/-- The early part of Lemma 2.2 for the actual common-innovation coupling.
The bound is uniform over realizable sparse histories and all horizons at
most `d^100`, without any return-probability hypothesis. -/
theorem short_time_cutoff_agreement.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ h₁ : ℝ, h₁ ≤ h₀ → ∀ {Ω : Type u} [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config → Measurable config →
      ∀ {s : Space d × Set (Space d)}, SparseCutoffState (unitVolumeRadius d) (Real.exp (h₁*d)) s →
      ∀ m ≤ d^100, let Y := sampledCutoffRun (unitVolumeRadius d) config
      cutoffInnovationLaw hd μ {w | ∃ j < m,
        (Y s w (j+1)).1 - (Y s w j).1 ≠ (Y (s.1,∅) w (j+1)).1 - (Y (s.1,∅) w j).1} ≤
        ENNReal.ofReal (Real.exp (-c*d)) := by
  refine ⟨-Real.log 0.95, Real.log 1.01, neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)),
    Real.log_pos (by norm_num), ?_⟩
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 100
    (by norm_num : (1 : ℝ) < 1.01)).bound (by norm_num : (0 : ℝ) < 1/100)] with d hg
  intro hd h₁ hh Ω _ μ _ config hp hc s hs m hm
  apply (cutoff_common_increment_error hd hp hc hs m).trans
  have hg' : (d : ℝ)^100 ≤ 1/100*(1.01 : ℝ)^d := by
    simpa only [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg d) _),
      Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1.01) d)] using hg
  have hm' : (m : ℝ) ≤ (d : ℝ)^100 := by exact_mod_cast hm
  have hscale : 4*2.1^4*(m : ℝ) ≤ (1.01 : ℝ)^d := by
    linarith only [hm', hg', (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hM : (m : ℝ) ≤ (1.01 : ℝ)^d := by linarith only [hm', hg', pow_nonneg (by norm_num : (0 : ℝ) ≤ 1.01) d]
  have hH : Real.exp (h₁*d) ≤ (1.01 : ℝ)^d := by
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 1.01)] using Real.exp_le_exp.mpr hh
  have h1 : (1 : ℝ) ≤ 1.01^d := one_le_pow₀ (by norm_num)
  have hroot : Real.sqrt 3 ≤ 1.74 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_nonneg (Real.sqrt 3 - 1.74)]
  rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by norm_num),
    ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ((Real.exp (h₁*d) + 1 + 2*m)/4) * (4*2.1^4*m) * (1.05*Real.sqrt 3/2)^d := by ring
    _ ≤ 1.01^d * 1.01^d * (1.05*Real.sqrt 3/2)^d := by
      gcongr
      linarith
    _ = ((1.01 : ℝ)*1.01*(1.05*Real.sqrt 3/2))^d := by rw [mul_pow, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

end Capacity.Paper62
