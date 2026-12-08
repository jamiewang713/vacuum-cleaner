import Capacity.Section4BrownianProfileAssembly928
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Deterministic finite pasting of independent Brownian paths.

The clocks allocate each elapsed unit of time to precisely one block.  The
Gaussian law, covariance and continuity are proved from the independent
block laws; no Brownian law for the pasted process is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace Capacity.Draft928

set_option backward.isDefEq.respectTransparency false in
/-- Independent Brownian motions run on monotone continuous clocks whose
sum is physical time form one standard Brownian motion. -/
theorem standardBrownianMotion_clock_sum928 {d : ℕ} {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → Space d}
    (hB : ∀ i, StandardBrownianMotion (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P)
    (f : ι → ℝ≥0 → ℝ≥0) (hcont : ∀ i, Continuous (f i))
    (hmono : ∀ i, Monotone (f i)) (hsum : ∀ t, ∑ i, f i t = t) :
    StandardBrownianMotion (fun t ω => ∑ i, B i (f i t) ω) P where
  measurable t := Finset.measurable_sum _ (fun i _ => (hB i).measurable _)
  gaussian := by
    constructor
    intro I
    have hg : ∀ i, HasGaussianLaw
        (fun ω => fun t : I => B i (f i t) ω) P :=
      fun i => ((hB i).gaussian.comp_right (f i)).hasGaussianLaw I
    have hi : iIndepFun (fun i ω => fun t : I => B i (f i t) ω) P :=
      hind.comp (fun i (b : ℝ≥0 → Space d) => fun t : I => b (f i t))
        (fun i => measurable_pi_lambda _ (fun t => measurable_pi_apply _))
    convert! (iIndepFun.hasGaussianLaw_fun_sum hg hi) using 1
    ext ω t
    simp
  mean t := by
    rw [integral_finsetSum _ (fun i _ =>
      ((hB i).gaussian.hasGaussianLaw_eval (f i t)).integrable)]
    simp only [(hB _).mean, Finset.sum_const_zero]
  covariance a b s t := by
    have hm (i : ι) (u : ℝ≥0) (j : Fin d) :
        MemLp (fun ω => B i (f i u) ω j) 2 P :=
      (((hB i).gaussian.hasGaussianLaw_eval (f i u)).map
        (EuclideanSpace.proj j)).memLp_two
    have hoff (i j : ι) (hij : i ≠ j) :
        cov[fun ω => B i (f i s) ω a, fun ω => B j (f j t) ω b; P] = 0 := by
      apply IndepFun.covariance_eq_zero _ (hm i s a) (hm j t b)
      exact (hind.indepFun hij).comp
        ((EuclideanSpace.proj a : Space d →L[ℝ] ℝ).continuous.measurable.comp
          (measurable_pi_apply (f i s)))
        ((EuclideanSpace.proj b : Space d →L[ℝ] ℝ).continuous.measurable.comp
          (measurable_pi_apply (f j t)))
    have hmin (i : ι) : min (f i s) (f i t) = f i (min s t) := by
      rcases le_total s t with h | h
      · rw [min_eq_left h, min_eq_left (hmono i h)]
      · rw [min_eq_right h, min_eq_right (hmono i h)]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [covariance_fun_sum_fun_sum (fun i => hm i s a) (fun i => hm i t b)]
    have hdiag (i : ι) :
        (∑ j, cov[fun ω => B i (f i s) ω a, fun ω => B j (f j t) ω b; P]) =
          if a = b then (f i (min s t) : ℝ) else 0 := by
      rw [Finset.sum_eq_single i]
      · rw [(hB i).covariance, hmin]
        split_ifs <;> simp
      · intro j _ hji
        exact hoff i j hji.symm
      · simp
    simp_rw [hdiag]
    split_ifs with hab
    · exact_mod_cast hsum (min s t)
    · simp
  continuous_paths := by
    have hc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => B i t ω) :=
      ae_all_iff.mpr (fun i => (hB i).continuous_paths)
    filter_upwards [hc] with ω hω
    exact continuous_finsetSum _ (fun i _ => (hω i).comp (hcont i))

/-- The clock of a stopped block, with one final block left running. -/
def brownianPastingClock928 (K : ℕ) (cut : ℕ → ℝ≥0)
    (i : Fin (K + 1)) (t : ℝ≥0) : ℝ≥0 :=
  if (i : ℕ) < K then min (t - cut i) (cut (i + 1) - cut i)
  else t - cut K

private theorem stopped_clock_eq928 {a b : ℝ≥0} (hab : a ≤ b) (t : ℝ≥0) :
    min (t - a) (b - a) = min t b - min t a := by
  by_cases hta : t ≤ a
  · rw [tsub_eq_zero_of_le hta, min_eq_left (zero_le),
      min_eq_left (hta.trans hab), min_eq_left hta, tsub_self]
  · have hat : a ≤ t := le_of_not_ge hta
    by_cases htb : t ≤ b
    · rw [min_eq_left (tsub_le_tsub_right htb a), min_eq_left htb,
        min_eq_right hat]
    · have hbt : b ≤ t := le_of_not_ge htb
      rw [min_eq_right (tsub_le_tsub_right hbt a), min_eq_right hbt,
        min_eq_right hat]

theorem brownianPastingClock928_continuous (K : ℕ) (cut : ℕ → ℝ≥0)
    (i : Fin (K + 1)) : Continuous (brownianPastingClock928 K cut i) := by
  unfold brownianPastingClock928
  split_ifs <;> fun_prop

theorem brownianPastingClock928_monotone (K : ℕ) (cut : ℕ → ℝ≥0)
    (i : Fin (K + 1)) : Monotone (brownianPastingClock928 K cut i) := by
  intro s t hst
  unfold brownianPastingClock928
  split_ifs
  · exact min_le_min_right _ (tsub_le_tsub_right hst _)
  · exact tsub_le_tsub_right hst _

theorem brownianPastingClock928_sum (K : ℕ) (cut : ℕ → ℝ≥0)
    (hcut : Monotone cut) (hzero : cut 0 = 0) (t : ℝ≥0) :
    ∑ i, brownianPastingClock928 K cut i t = t := by
  rw [Fin.sum_univ_castSucc]
  have hearly (i : Fin K) : brownianPastingClock928 K cut i.castSucc t =
      min t (cut (i + 1)) - min t (cut i) := by
    simp only [brownianPastingClock928, Fin.val_castSucc, i.isLt, if_true]
    exact stopped_clock_eq928 (hcut (Nat.le_add_right _ _)) t
  simp_rw [hearly]
  rw [Fin.sum_univ_eq_sum_range
    (fun n => min t (cut (n + 1)) - min t (cut n)) K]
  rw [Finset.sum_range_tsub (fun i j hij => min_le_min_left t (hcut hij))]
  simp only [hzero, min_zero, tsub_zero, brownianPastingClock928, Fin.val_last,
    lt_self_iff_false, if_false]
  rw [add_comm]
  exact tsub_add_min

/-- Pasting any finite number of independent Brownian blocks at deterministic
nondecreasing cuts produces Brownian motion for all nonnegative times. The
last block is never stopped, and repeated cuts (zero durations) are allowed. -/
theorem standardBrownianMotion_finite_pasting928 {d K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin (K + 1) → ℝ≥0 → Ω → Space d}
    (hB : ∀ i, StandardBrownianMotion (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P)
    (cut : ℕ → ℝ≥0) (hcut : Monotone cut) (hzero : cut 0 = 0) :
    StandardBrownianMotion
      (fun t ω => ∑ i, B i (brownianPastingClock928 K cut i t) ω) P :=
  standardBrownianMotion_clock_sum928 hB hind (brownianPastingClock928 K cut)
    (brownianPastingClock928_continuous K cut)
    (brownianPastingClock928_monotone K cut)
    (brownianPastingClock928_sum K cut hcut hzero)

/-- Brownian pasting on the independent product coupling constructed for
the block profile. This is a constructed law on that same probability space. -/
theorem IndependentBrownianBlockCoupling928.pasted_brownian {d K : ℕ}
    {law : Parameters.FreshLaw d}
    (p : IndependentBrownianBlockCoupling928 law (K + 1))
    (cut : ℕ → ℝ≥0) (hcut : Monotone cut) (hzero : cut 0 = 0) :
    StandardBrownianMotion
      (fun t ω => ∑ i, p.B i (brownianPastingClock928 K cut i t) ω) p.μ := by
  let := p.probability
  apply standardBrownianMotion_finite_pasting928 p.brownian _ cut hcut hzero
  exact p.independent.comp (fun _ => Prod.snd) (fun _ => measurable_snd)

/-- Cumulative deterministic nonnegative block durations. Only the first
`K` durations are used when pasting `K + 1` Brownian paths. -/
def brownianDurationCut928 (duration : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ∑ j ∈ Finset.range n, duration j

theorem brownianDurationCut928_monotone (duration : ℕ → ℝ≥0) :
    Monotone (brownianDurationCut928 duration) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

@[simp] theorem brownianDurationCut928_zero (duration : ℕ → ℝ≥0) :
    brownianDurationCut928 duration 0 = 0 := by
  simp [brownianDurationCut928]

theorem brownianPastingClock928_of_duration {K : ℕ} (duration : ℕ → ℝ≥0)
    (i : Fin (K + 1)) (hi : (i : ℕ) < K) (t : ℝ≥0) :
    brownianPastingClock928 K (brownianDurationCut928 duration) i t =
      min (t - brownianDurationCut928 duration i) (duration i) := by
  simp [brownianPastingClock928, hi, brownianDurationCut928, Finset.sum_range_succ]

/-- The actual independent block coupling admits Brownian pasting for every
deterministic sequence of nonnegative durations. No stochastic pasting or
Gaussianity assumption is added. -/
theorem IndependentBrownianBlockCoupling928.pasted_brownian_of_duration
    {d K : ℕ} {law : Parameters.FreshLaw d}
    (p : IndependentBrownianBlockCoupling928 law (K + 1))
    (duration : ℕ → ℝ≥0) :
    StandardBrownianMotion
      (fun t ω => ∑ i, p.B i
        (brownianPastingClock928 K (brownianDurationCut928 duration) i t) ω) p.μ :=
  p.pasted_brownian (brownianDurationCut928 duration)
    (brownianDurationCut928_monotone duration) (brownianDurationCut928_zero duration)

end Capacity.Draft928
